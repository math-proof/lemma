# Reverse Polish Notation (postfix expression)
# 10 10 * 4 - 4 /
#  3  1 + 2 4 + * 
#  1  3 4 4 + * *
from patch.parser.latex import *
from std.format import *
import random, re
from patch import __set__
from collections import defaultdict
import sympy
from .rl import get_messages

def generate_operators(operators):
    # in all 4 * 4 * 4 possible combinations
    for op1 in operators:
        for op2 in operators:
            for op3 in operators:
                yield op1, op2, op3

def generate_operands(operands):
    assert all(1 <= operand <= 10 for operand in operands)
    assert len(operands) == 4

    from std.combinatorics import generate_all_permutation
    yield from generate_all_permutation(operands)


def generate_postfix(operators, operands):
    for op1, op2, op3 in generate_operators(operators):
        for v1, v2, v3, v4 in generate_operands(operands):
            yield v1, v2, op1, v3, op2, v4, op3
            yield v1, v2, op1, v3, v4, op2, op3
            yield v1, v2, v3, v4, op1, op2, op3


def eval_postfix(expressions):
    stack = []

    for token in expressions:
        if callable(token):
            # Pop two operands for binary operators
            operand2 = stack.pop()
            operand1 = stack.pop()
            token = token(operand1, operand2)
        stack.append(token)

    val, = stack
    return val


def eval_prefix(expressions):
    stack = []

    for token in reversed(expressions):
        if callable(token):
            # Pop two operands for binary operators
            operand1 = stack.pop()
            operand2 = stack.pop()
            token = token(operand1, operand2)
        stack.append(token)

    val, = stack
    return val

def solve_puzzle(digits):
    results = defaultdict(set)
    digits = [*digits]
    random.shuffle(digits)
    for postfix in generate_postfix(
        [sympy.Add, sympy.Sub, sympy.Mul, sympy.Div],
        digits
    ):
        value = eval_postfix(postfix)
        if not isinstance(value, sympy.Integer) or value < 0 or value > 100:
            continue
        value = int(value)
        results[value].add(postfix)

    for key in results:
        random.shuffle(digits)
        yield key, digits, results[key]

def generate_digits():
    for d1 in range(1, 11):
        for d2 in range(1, d1 + 1):
            for d3 in range(1, d2 + 1):
                for d4 in range(1, d3 + 1):
                    yield d1, d2, d3, d4

class Expr:
    def __add__(self, other):
        return Add(self, other)

    def __sub__(self, other):
        return Sub(self, other)

    def __mul__(self, other):
        return Mul(self, other)

    def __truediv__(self, other):
        return Div(self, other)

class Constant(Expr):
    def __init__(self, val):
        self.val = val

    def __str__(self):
        return str(self.val)

class Operator(Expr):

    def __init__(self, lhs, rhs):
        self.lhs = lhs
        self.rhs = rhs

    def prefix(self):
        expr = [self.operator]
        if isinstance(lhs := self.lhs, Operator):
            expr.extend(lhs.prefix())
        else:
            expr.append(lhs)

        if isinstance(rhs := self.rhs, Operator):
            expr.extend(rhs.prefix())
        else:
            expr.append(rhs)
        return expr

class Add(Operator):
    op = '+'
    operator = sympy.Add

    def __str__(self):
        return f'{self.lhs} {self.op} {self.rhs}'

class Sub(Operator):
    op = '-'
    operator = sympy.Sub

    def __str__(self):
        lhs = self.lhs
        rhs = self.rhs
        if isinstance(rhs, (Add, Sub)):
            rhs = '(%s)' % rhs
        return f'{lhs} {self.op} {rhs}'

class Div(Operator):
    op = '/'
    operator = sympy.Div

    def __str__(self):
        lhs = self.lhs
        if isinstance(lhs, (Add, Sub)):
            lhs = '(%s)' % lhs
        rhs = self.rhs
        if isinstance(rhs, (Add, Sub, Mul, Div)):
            rhs = '(%s)' % rhs
        return f'{lhs} {self.op} {rhs}'

class Mul(Operator):
    op = '*'
    operator = sympy.Mul

    def __str__(self):
        lhs = self.lhs
        if isinstance(lhs, (Add, Sub)):
            lhs = '(%s)' % lhs
        rhs = self.rhs
        if isinstance(rhs, (Add, Sub)):
            rhs = '(%s)' % rhs
        return f'{lhs} {self.op} {rhs}'


def preprocess_postfix_to_infix(expression):
    for i, token in enumerate(expression):
        if isinstance(token, int):
            expression[i] = Constant(token)
    return expression


def preprocess_postfix_to_prefix(expression):
    for i, token in enumerate(expression):
        match token:
            case int():
                ...
            case sympy.Add:
                expression[i] = Add
            case sympy.Sub:
                expression[i] = Sub
            case sympy.Mul:
                expression[i] = Mul
            case sympy.Div:
                expression[i] = Div
    return expression

def Polish_to_str(expression):
    s = []
    for token in expression:
        match token:
            case int():
                s.append(str(token))
            case sympy.Add:
                s.append('+')
            case sympy.Sub:
                s.append('-')
            case sympy.Mul:
                s.append('*')
            case sympy.Div:
                s.append('/')
    return ' '.join(s)


def str_to_Polish(expression):
    stack = []
    for m in re.finditer(r'\S+', expression):
        token = m.group()
        if token.isdigit():
            stack.append(int(token))
        else:
            match token:
                case '+':
                    stack.append(sympy.Add)
                case '-':
                    stack.append(sympy.Sub)
                case '*':
                    stack.append(sympy.Mul)
                case '/':
                    stack.append(sympy.Div)
    return stack

def generate_solutions():
    for digits in generate_digits():
        yield from solve_puzzle(digits)

def to_ascii(infix):
    return re.sub(
        minus, '-', 
        infix.replace('（', '(').replace('）', ')').replace('＋', '+').replace('×', '*').replace('÷', '/')
    )

def get_sep(lang, allow_empty=False):
    sep = ' ', ', '
    if lang == 'cn':
        sep += '，', '、'
    if allow_empty:
        sep += '',
    sep, = random.sample(sep, 1)
    return sep

def generate_prompt():
    for value, digits, solutions in generate_solutions():
        parentheses, = random.sample(('()', '（）'), 1)
        digits = [*map(str, digits)]
        minusSign, = random.sample(minus, 1)
        if random.randrange(0, 2):
            lang = 'cn'
            游戏, = random.sample((
                '游戏',
                '问题',
                '试题',
                '难题',
                '谜题',
            ), 1)
            if random.randrange(0, 2):
                游戏 = '数学' + 游戏
            digits = get_sep(lang).join(digits)
            [*符号], = random.sample((
                '加減乘除',
                f'＋{minusSign}×÷',
                '+-*/'
            ), 1)
            random.shuffle(符号)
            符号 = get_sep(lang, True).join(符号)
            及, = random.sample((
                '及',
                '和',
                '以及',
                '或',
                '或者',
            ), 1)
            对, = random.sample((
                '对',
                '将'
            ), 1)
            用, = random.sample((
                '使用',
                '用'
            ), 1)
            及括号 = f'{及}括号{parentheses}'
            给定 = '给定'
            if random.randrange(0, 2):
                给定 += '的'
            算术, = random.sample((
                '中缀', 
                '算术'
            ), 1)
            生成, = random.sample((
                '生成', 
                '凑成',
                '构造',
            ), 1)
            等于, = random.sample((
                '等于',
                '为',
                '是',
            ), 1)
            结果, = random.sample((
                '结果',
                '值',
            ), 1)
            运算, = random.sample((
                '运算', 
                '计算', 
                '',
            ), 1)
            结果 = 运算 + 结果
            user_prompt = f'''{value}点{游戏}：{对}给定的四个数字进行一定的排列，{用}{符号}运算符{及括号}{生成}一个{算术}表达式，并使其{结果}{等于}{value}。
{给定}数字是：{digits}
{算术}表达式：'''
        else:
            lang = 'en'
            Game, = random.sample((
                'Game',
                'Puzzle',
                'Problem',
            ), 1)
            if random.randrange(0, 2):
                Game = 'Math ' + Game
            digits = get_sep(lang).join(digits)
            operator_names = ['addition', 'subtraction', 'multiplication', 'division']
            [*operators], = random.sample((
                operator_names,
                f'＋{minusSign}×÷',
                '+-*/'
            ), 1)
            random.shuffle(operators)
            operators = get_sep(lang, operators[0] not in operator_names).join(operators)
            equals, = random.sample((
                'equals',
                'results in',
                'evaluates to',
                'is equal to',
            ), 1)
            a = 'an'
            along, = random.sample((
                'along',
                'together',
            ), 1)
            with_parentheses = f'{along} with parentheses {parentheses} '
            given, = random.sample((
                'given',
                'provided'
            ), 1)
            expr_type, = random.sample((
                'infix', 
                'arithmetical',
                'arithmetic'
            ), 1)
            four, = random.sample((
                '4', 
                'four',
            ), 1)
            numbers, = random.sample((
                'digits', 
                'numbers',
            ), 1)
            Arrange, = random.sample((
                'Arrange', 
                'Rearrange',
                'Permute',
            ), 1)
            if random.randrange(0, 2):
                Game = f"{value} {Game}"
            else:
                Game = f"{Game} {value}"
            generate, = random.sample((
                'generate', 
                'construct',
                'create',
            ), 1)
            user_prompt = f'''{Game}: {Arrange} the given {four} {numbers} in a certain order and use the {operators} operators {with_parentheses}to {generate} {a} {expr_type} expression that {equals} {value}.
{numbers.title()} {given}: {digits}
{expr_type.title()} expression: '''
        
        answers = set()
        for postfix in solutions:
            expression = list(postfix)
            for i, token in enumerate(expression):
                if isinstance(token, int) or isinstance(token, sympy.Integer):
                    expression[i] = Constant(token)
                elif token == sympy.Add:
                    expression[i] = Add
                elif token == sympy.Sub:
                    expression[i] = Sub
                elif token == sympy.Mul:
                    expression[i] = Mul
                elif token == sympy.Div:
                    expression[i] = Div
            answers.add(str(eval_postfix(expression)).replace('+', '＋').replace('*', '×').replace('/', '÷'))
        
        answer = '\n'.join(f'\\[ {expr} = {value} \\]' for expr in sorted(answers))
        yield get_messages(lang, user_prompt, answer)

def normalize_value(expr):
    if isinstance(expr, sympy.Integer):
        return int(expr)
    if isinstance(expr, sympy.Float):
        return float(expr)
    return expr

def node_numbers(expr):
    match expr:
        case LatexNumber():
            yield int(expr.text)
        case LatexInfix():
            if not expr.is_operator('='):
                yield from node_numbers(expr.left)
            yield from node_numbers(expr.right)
        case LatexBrace():
            yield from node_numbers(expr.arg)
        case LatexParenthesisGroup() | LatexSizingGroup():
            children = expr.children
            if len(children) == 1:
                [child] = children
                yield from node_numbers(child)
        case LatexArgsSpaceSeparated() | LatexArgsNullSeparated():
            for arg in expr.args:
                yield from node_numbers(arg)
        case LatexUnaryFunction():
            if expr := expr.unboxed():
                yield from node_numbers(expr)
        case LatexBinary():
            command, *args = expr.args
            if isinstance(command, LatexCommand) and len(args) == 2:
                left, right = args
                if command.text in frac:
                    yield from node_numbers(left)
                    yield from node_numbers(right)
        case LatexFloat():
            yield float(''.join(arg.text for arg in expr.args))

def extract_expr(expr, value):
    match expr:
        case LatexInfix():
            if expr.operator.text == '=':
                return expr
        case LatexArgsSpaceSeparated() | LatexArgsNullSeparated():
            expr = expr.filter_space()
            if len(expr.args) == 1:
                expr = expr.args[0]
                if isinstance(expr, LatexInfix) and expr.operator.text == '=':
                    return expr
                elif isinstance(expr, LatexUnaryFunction):
                    return extract_expr(expr, value)
        case LatexBinary():
            ...
        case LatexUnaryFunction():
            if expr := expr.unboxed():
                if isinstance(expr, LatexBrace):
                    expr = expr.arg
                    if isinstance(expr, LatexInfix):
                        if expr.operator.text == '=':
                            return expr
            else:
                return
        case _:
            return
    return LatexInfix(expr, LatexCommand('='), LatexNumber(value))

def get_puzzle_value(prompt):
    if (m := re.search(r'(\d+)(点(数学)?(游戏|[问试难谜]题)：| (Math )?(Game|Puzzle|Problem):)', prompt)) or (m := re.search(r'(?:Math )?(?:Game|Puzzle|Problem) (\d+):', prompt)):
        return m[1]

def verification_reward(prompt, expr, block, value):
    value = int(value)
    if normalize_value(expr.left.sympy) == normalize_value(expr.right.sympy) == value:
        if [*node_numbers(expr.right)] == [value]:
            expr = expr.left
        elif [*node_numbers(expr.left)] == [value]:
            expr = expr.right
        else:
            return -20
        [*numbers] = node_numbers(expr)
        if len(numbers) == 4:
            numbers.sort()
            m = re.search(r"(?:(?:Number|Digit)s (?:given|provided): |给定的?数字是：)(\d+(?:\W+\d+){3})\s*\n", prompt)
            gold_numbers = re.split(r'\W+', m[1])
            [*gold_numbers] = map(int, gold_numbers)
            gold_numbers.sort()
            if numbers == gold_numbers:
                score = 40
                if block == '\\[':
                    score += 36
                elif block == '\\(':
                    score += 25
                elif block == '$':
                    score += 15
                elif block == '$$':
                    score += 5
                return score
    return -20

extra_format = ()