import operator, random, regex as re
from patch.parser.latex import *
from std.format import *
from .rl import get_messages
mod_operator = '\\pmod', '\\bmod', '\\mod', '\\%'

latex2operator = {
    '=' : operator.eq,
    '&=' : operator.eq,
    '&=&' : operator.eq,

    '＋' : operator.add, 
    '+' : operator.add,

    '\\div': operator.floordiv,
    '÷' : operator.floordiv,
    '/' : operator.floordiv,

    '\\times': operator.mul,
    '\\cdot':operator.mul,
    '×' : operator.mul,
    '*':operator.mul,
}

latex2operator |= {o : operator.mod for o in mod_operator}
latex2operator |= {o : operator.sub for o in minus}

def generate_expr():
    for d1 in range(11, 1000):
        if d1 % 10 == 0 or random.random() > 0.4:
            continue

        for d2 in range(11, d1 + 1):
            if d2 % 10 == 0 or random.random() > 0.4:
                continue

            op, = random.sample([
                operator.add, operator.sub, operator.mul, operator.floordiv, operator.mod
            ], 1)

            if op == operator.floordiv:
                if random.randrange(0, 2):
                    yield d1 * d2, d1, op
                else:
                    yield d1 * d2, d2, op
            elif op == operator.mod:
                if random.randrange(0, 2):
                    rem = random.randrange(0, d1)
                    yield d1 * d2 + rem, d1, op
                else:
                    rem = random.randrange(0, d2)
                    yield d1 * d2 + rem, d2, op
            else:
                if random.randrange(0, 2):
                    yield d2, d1, op
                else:
                    yield d1, d2, op

def generate_prompt():
    for d1, d2, op in generate_expr():
        solution = op(d1, d2)
        lang, = random.sample([
            'en', 'cn'
        ], 1)
        prefix = suffix = None
        match op:
            case operator.add:
                match lang:
                    case 'en':
                        op = 'plus'
                    case 'cn':
                        op, = random.sample([
                            '加', '加上'
                        ], 1)
                op, = random.sample([
                    '+', '＋', op
                ], 1)

            case operator.sub:
                match lang:
                    case 'en':
                        op = 'minus'
                    case 'cn':
                        op, = random.sample([
                            '减', '减去', '减掉'
                        ], 1)
                op, = random.sample([
                    *minus, op
                ], 1)

            case operator.mul:
                match lang:
                    case 'en':
                        op = 'times'
                    case 'cn':
                        op, = random.sample([
                            '乘', '乘以', '乘上'
                        ], 1)
                op, = random.sample([
                    '*', '×', op
                ], 1)

            case operator.floordiv:
                match lang:
                    case 'en':
                        op = 'divided by'
                    case 'cn':
                        op, = random.sample([
                            '除以', '除上'
                        ], 1)
                op, = random.sample([
                    '/', '÷', op
                ], 1)

            case operator.mod:
                match lang:
                    case 'en':
                        op = 'mod'
                        div = 'divided by'
                        prefix, = random.sample([
                            'the remainder of ', ''
                        ], 1)
                    case 'cn':
                        op = '取模'
                        div, = random.sample([
                            '除以', '除上'
                        ], 1)
                        suffix, = random.sample([
                            '的余数', ''
                        ], 1)
                if prefix or suffix:
                    op, = random.sample([
                        '/', '÷', div
                    ], 1)
                else:
                    op, = random.sample([
                        '%', op
                    ], 1)
        infix = f"{d1} {op} {d2}"
        if prefix:
            infix = f"{prefix}{infix}"
        elif suffix:
            infix = f"{infix}{suffix}"
        match lang:
            case 'cn':
                计算, = random.sample([
                    '计算',
                    '提供计算式的值',
                    '告诉我',
                ], 1)
                if random.randrange(0, 2):
                    计算 = f'请{计算}'

                equals, = random.sample([
                    ' = ',
                    ' ＝ ',
                    '等于',
                    '等於',
                    '是',
                ], 1)
                多少, = random.sample([
                    '?',
                    '？',
                    '多少',
                    '几'
                ], 1)
                user_prompt = f'{计算}：{infix}{equals}{多少}'
            case 'en':
                equals, = random.sample([
                    '=',
                    '＝',
                    'equals',
                ], 1)
                que, = random.sample([
                    '?',
                    '？',
                ], 1)
                if random.randrange(0, 2):
                    calculate, = random.sample([
                        'Calculate',
                        'Determine',
                        'Give me the result',
                        'Give me the result of',
                        'Give me the value',
                        'Give me the value of',
                    ], 1)
                    Please, = random.sample([
                        'Please ',
                        'Try to ',
                        ''
                    ], 1)
                    if Please:
                        calculate = calculate.lower()
                    calculate = f'{Please}{calculate}'
                    user_prompt = f'{calculate}: {infix} {equals}{que}'
                else:
                    whats, = random.sample([
                        'What is',
                        'What’s',
                        "What's",
                    ], 1)
                    if random.randrange(0, 2):
                        whats += " the value of"
                    user_prompt = f'{whats} {infix}{que}'
        yield get_messages(lang, user_prompt, r"\[%d\]" % solution)

def extract_expr(expr):
    match expr:
        case LatexNumber():
            return int(expr.text)
        case LatexFloat():
            return float(''.join(arg.text for arg in expr.args))
        case LatexUnaryFunction():
            if num := expr.unboxed():
                return extract_expr(num)
        case LatexArgsNullSeparated() | LatexArgsSpaceSeparated():
            args = expr.filter_space().filter_comma().args
            if all(isinstance(arg, LatexNumber) for arg in args):
                return int(''.join(arg.text for arg in args))
            if len(args) == 1:
                return extract_expr(args[0])
            if len(args) == 2:
                if isinstance(integer := args[0], LatexNumber) and isinstance(fraction := args[1], LatexBinary) and len(fraction.args) == 3:
                    op, first, second = fraction.args
                    if isinstance(op, LatexCommand) and op.text in frac:
                        if isinstance(first := extract_expr(first), int) and isinstance(second := extract_expr(second), int):
                            return int(integer.text) + first / second
                elif args[0].is_text():
                    return extract_expr(args[1])
                elif args[1].is_text():
                    return extract_expr(args[0])
        case LatexInfix():
            if isinstance(expr.operator, LatexCommand):
                op = expr.operator.text
                match op:
                    case r'\\':
                        if last := expr.right:
                            if isinstance(last, LatexInfix):
                                operators = '=', r'\Rightarrow', r'\rightarrow', r"\implies", r"\iff",  r"\leftrightarrow", r"\Leftrightarrow"
                                left = last.left
                                right = last.right
                                if left.is_void() and last.is_operator(*operators) or \
                                    (left.is_void() or isinstance(left, LatexInfix) and left.is_operator(*operators) and left.left.is_void() and left.right.is_void()) and last.is_operator('&'):
                                    return extract_expr(right)
                                if last.is_operator('&') and right:
                                    if right.is_void():
                                        return extract_expr(left)
                                    return extract_expr(right)
                                return last.sympy
                            elif last.is_hline():
                                return extract_expr(expr.left)
                            elif isinstance(last, (LatexArgsSpaceSeparated, LatexArgsNullSeparated)):
                                args = [arg for arg in last.args if not arg.is_void()]
                                if len(args) == 1:
                                    return extract_expr(args[0])
                            return ()
                        return extract_expr(expr.left)
                    case r'\equiv':
                        if isinstance(mod := expr.right, LatexInfix) and mod.is_operator(*mod_operator):
                            return operator.eq, (operator.mod, extract_expr(expr.left), extract_expr(mod.right)), extract_expr(mod.left)
                    case '&':
                        return extract_expr(expr.right)
                    case _:
                        if op := latex2operator.get(op):
                            return op, extract_expr(expr.left), extract_expr(expr.right)
        case LatexBrace():
            return extract_expr(expr.arg)
        case LatexEnvironment():
            children = expr.children
            if len(children) == 1:
                expr, = children
            elif len(children) == 2:
                rcl, expr = children
                if isinstance(rcl, LatexBrace) and isinstance(rcl := rcl.arg, LatexText) and re.fullmatch("[rcl]+", rcl.text):
                    pass
                else:
                    return ()
            else:
                return ()
            return extract_expr(expr)
        case LatexUnaryOperator():
            if isinstance(op := expr.operator, (LatexText, LatexCommand)):
                num = extract_expr(expr.arg)
                match op.text:
                    case '-' | '−' | '–' | '－':
                        op = operator.neg
                    case '+':
                        op = operator.pos
                    case _:
                        return ()
                if isinstance(num, (int, float)):
                    return op(num)
                return op, num
            return ()
        case LatexBinary():
            if len(expr.args) == 3 and \
            isinstance(op := expr.args[0], LatexCommand) and op.text in frac and \
            isinstance(left := extract_expr(expr.args[1]), (int, float)) and \
            isinstance(right := extract_expr(expr.args[2]), (int, float)):
                return operator.floordiv, left, right
        case LatexParenthesisGroup() | LatexSizingGroup():
            children = expr.children
            if len(children) != 1:
                return ()
            [child] = children
            return extract_expr(child)

operators_regex = [
    '[＋+]|plus|加上?',
    f'[{minus}]|minus|减[去掉]?',
    '[×*]|times|乘[以上]?',
    '[÷/]|divided by|除[以上]',
    '[%]|mod|取模',
]
operators_regex = ["(%s)" % op for op in operators_regex]
operators_regex = '|'.join(operators_regex)
operators_regex = fr"(\d+) *(?:{operators_regex}) *(\d+)"

def get_oracle(prompt):
    m = re.search(operators_regex, prompt)
    if m[2]:
        op = operator.add
    elif m[3]:
        op = operator.sub
    elif m[4]:
        op = operator.mul
    elif m[5]:
        if re.search(r'余数|\bremainder\b', prompt):
            op = operator.mod
        else:
            op = operator.floordiv
    elif m[6]:
        op = operator.mod
    else:
        return 0
    left = int(m[1])
    right = int(m[7])
    return r"\[%d\]" % op(left, right)

def verification_reward(oracle, num, block):
    oracle = int(oracle[0])
    if isinstance(num, tuple):
        if len(num) != 3:
            return -20
        op, infix, num = num
        match op:
            case operator.sub:
                if infix is None:
                    num = -num
            case operator.eq:
                ...
            case _:
                return
        if infix is None:
            if isinstance(num, tuple) and len(num) == 3:
                eq, infix, num = num
                if eq != operator.eq:
                    return -20
            elif isinstance(num, (int, float)):
                infix = num
            else:
                return -20
        if isinstance(infix, tuple):
            if len(infix) != 3:
                return -20
            _op, _left, _right = infix
            if _op and _left and _right:
                try:
                    if _op(_left, _right) != oracle:
                        return -20
                except:
                    return -20
        elif infix != num:
            return -20
        while isinstance(num, tuple):
            if len(num) != 3:
                return -20
            op, left, num = num
            if op != operator.eq:
                return -20
    if oracle == num:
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


extra_format = fr'[{minus}]?\d+(?:[.,]\d*)?(?=\W*$)',