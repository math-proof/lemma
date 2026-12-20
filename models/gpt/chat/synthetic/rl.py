'''
todo tasks:
- Check if a number is prime. sympy.isprime
- Find the prime factors of a number
- 证明哥德巴赫猜想验证/Goldbach's Conjecture对于某个偶数n成立
- 证明弱哥德巴赫猜想验证/Weak Goldbach's Conjecture对于某个奇数n成立
- Can you find two or three numbers that add up to 100 and each of them has more than two prime factors?
- binary to decimal conversion or vice-versa
- alphebetical sorting
- count the number of words within a sentence
- count the number of characters of a given word
- Find the greatest common divisor (GCD) of two integers math.gcd(a, b)
- Find the least common multiple (LCM) of two integers math.lcm(a, b)
- Find the sum of all digits of a number.
- Find the sum of all ascii values of a given English word.
- calculate the sum of all unicode value of characters in a given Chinese word:
- Sort a list of integers
- Reverse the words of a given sentence.
- Count the frequency of each character in a string (json format)
- Determine if a given year is a leap year.
- determine the week day of a given date (year/month/date)
- Compute the number of vowels in a sentence.
- convert decimal to Roman numerals using M̅M̅M̅C̅M̅X̅C̅I̅X̅CMXCIX
- Convert Celsius to Fahrenheit : F = (C × 9/5) + 32 (0°C → 32.0°F) (min: -273.15°C -459.67°F)
- given a list, give me its 3rd ~ 6th elements. (1-based indexing) (json format)
- Find the intersection of two lists (unique common elements)
- Convert a hexadecimal string to decimal
- Find the longest word in a sentence
- Find the mode(s) of a list of numbers: statistics.mode([1, 2, 2, 3])
- Find the median of a list of numbers: statistics.median([1, 3, 2])
- Convert a Unix timestamp to a human-readable date
- Calculate the binomial coefficient of C(n, k)
- Find the Levenshtein distance between two strings: Levenshtein.distance("kitten", "sitting")
- Find the root of a simp equation (ax + b = 0) : numpy.roots([a, b])
- Find the roots of a quadratic equation (ax² + bx + c = 0) : numpy.roots([a, b, c])
- Find the a real root of a cubic equation (ax³ + bx² + cx + d = 0) : numpy.roots([a, b, c, d])
- Find the a real root of a quartic equation (ax⁴ + bx³ + cx² + dx + e = 0) : numpy.roots([a, b, c, d, e])
- Calculate the Euclidean distance between two points (x1,y1) and (x2,y2)
- Calculate the dot product of two vectors
- list the combinations of k chosen from n, C(n, k) from a given list (without using Python, json format)
- Calculate the sum of the digits of a number until it becomes a single digit (digital root) (\all n > 0, 1 + (n-1) % 9)
- Find the missing number in an arithmetic sequence (with one missing)
- how many words start with the letter {leadingLetter} in the sentence above
# Remove the spaces from the following sentence: It prevents users to suspect that there are some hidden products installed on theirs device.
# remove the vowel letters of the sentence: the caravan of non motorized vehicles and an elephant is traveling through the ancient asian tunnel.
# remove the consonant letters of the sentence: the caravan of non motorized vehicles and an elephant is traveling through the ancient asian tunnel.

# transform infix notation to reverse polish notation
# transform reverse polish notation to polish notation
# transform html table to markdown table, and vice versa
'''
import os, numpy, random
from functools import partial
from patch.parser.markdown import *
from patch.parser.reward.answer_breadth import answer_breadth
from patch.parser.reward.answer_depth import preprocess, answer_depth
from patch.parser.latex import *
from std.format import *
from std.debug import default_on_error
from patch import __set__, Inject
from patch.parser.reward import reward_score


@Inject
class LatexNode:
    def is_void(self):
        return isinstance(self, LatexCaret) or self.is_hline() or self.is_text()

    def is_alpha(self):
        return isinstance(self, LatexText) and self.text.isalpha() or \
            isinstance(self, LatexBrace) and self.arg.is_alpha() or \
            isinstance(self, (LatexArgsNullSeparated, LatexArgsSpaceSeparated)) and all(arg.is_alpha() for arg in self.args)

    def is_comma(self):
        return (isinstance(arg := self, LatexText) or \
            isinstance(self, LatexBrace) and (
                (isinstance(arg := self.arg, LatexText) or \
                    isinstance(arg, (LatexArgsNullSeparated, LatexArgsSpaceSeparated)) and len(args := arg.filter_space().args) == 1 and isinstance(arg := args[0], LatexText)
                ) 
            )
        ) and arg.text == ','

@__set__(LatexArgsNullSeparated, LatexArgsSpaceSeparated)
def filter_comma(self):
    [*args] = filter(
        lambda arg: not arg.is_comma(),
        self.args
    )
    return LatexArgsNullSeparated(args)

def get_system_prompt(lang):
    match lang:
        case 'cn':
            return fr"你将给定一道数学题。请逐步思考，并将最终答案写入LaTex代码块\[...\]中。"
        case 'en':
            return fr"You'll be assigned a math problem. Please think step by step and output the final answer within a LaTex code block\[...\]."

def get_messages(lang, prompt, answer):
    return [
        {'role': 'system', 'content': get_system_prompt(lang)},
        {'role': 'user', 'content': prompt},
        {'role': 'assistant', 'content': answer},
    ]

# maximum 23
@default_on_error({'score' : -30})
def answer_format(prompt, answer, **_):
    answer = preprocess(answer)
    parser = MarkdownParser.instance.build(answer)
    score = 0
    for node in parser.root.dfs():
        if isinstance(node, MarkdownP) and len(node.args) == 1 and isinstance(node := node.args[0], MarkdownText) and re.fullmatch(r'#+\W*', node.text):
            score -= 1
    if not score:
        breadth = min(answer_breadth(None, parser)['score'], 10)
        depth = min(answer_depth(None, parser)['score'], 3)
        score = 2 * breadth + depth + len(answer.encode()) / 128
    return {'score' : score}  # score ∈ [0, 23]

def test_reward(prompt, answer, rewards, verbose=True):
    from models.gpt.chat.synthetic.arithmetics import get_oracle
    oracle = get_oracle(prompt)
    from patch.rlhf.engine import RLHFEngine
    scores = {fn.__name__ : RLHFEngine._invoke_rule(fn, prompt, answer, oracle)['score'] for fn in rewards}
    for fn, val in scores.items():
        if val < 0 and verbose:
            print(f'{Fore.YELLOW}{fn} = {val}{Style.RESET_ALL}')
    score = float(reward_score(1, numpy.array([*scores.values()])))
    if verbose:
        print(f'{Fore.GREEN if score > 0 else Fore.YELLOW}reward.score = {score}{Style.RESET_ALL}')
    return score, scores

def latex_verify(oracle, latex, block, extract_expr, verification_reward):
    try:
        parser = LatexParser.instance
        parser.build(latex)
        for expr in parser.root.finditer(extract_expr):
            return verification_reward(oracle, expr, block)
        else:
            return -15
    except Exception as e:
        return -20

# maximum 76
def math_verify(answer, oracle, extract_expr, verification_reward, has_ended=True, extra_format=()):
    answer, block = preprocess_latex_answer(answer)
    parser = MarkdownParser.instance
    parser.build(oracle)
    oracle = [lex.arg.text for lex in parser.root.finditer(lambda node : node if isinstance(node, MarkdownLatex) else None)]
    parser.build(answer)
    verify = lambda *args : latex_verify(*args, extract_expr, verification_reward)
    verbosity = 0
    for lexNode in parser.root.finditer(lambda node : node if isinstance(node, MarkdownLatex) or isinstance(node, MarkdownPreCode) and node.lang == 'latex' else None, reverse=True, postorder=True):
        latex = lexNode.arg.text
        if re.fullmatch(r'\W*', latex):
            block = 0
            verbosity += 3
            continue
        if block is None:
            if isinstance(lexNode, MarkdownLatex):
                open_bracket = lexNode.block[0]
            else:
                open_bracket = None
        else:
            open_bracket = block
        score = verify(oracle, latex, open_bracket)
        if score < 0 and open_bracket != '\\[':
            verbosity += 2
            continue
        score -= verbosity
        break
    else:
        for i, latex in enumerate((r'\\begin\{([a-z*]+)\}.*?\\end\{\1\}', r'\\boxed\{.+?\}', *extra_format)):
            expr = []
            for m in re.finditer(latex, answer, re.S):
                expr.append(m[0])
            if expr:
                score = verify(oracle, expr[-1], block) - (i + 1) * 5
                break
        else:
            score = -30
    if not has_ended and score < 0:
        # the correctness of the answer is uncertain since the answer is not yet finished
        score = -1e-5  # this negative value will effectively zero out all other positive scores, but it is powerless to contribute to contrastive sampling since it is within the defined pruning threshold
    return {
        'score' : score,
    }

@default_on_error({'score' : -30})
def expr_verifier(answer, oracle, **kwargs):
    from models.gpt.chat.synthetic.puzzle_24 import extract_expr, verification_reward, extra_format
    expr = oracle.split("\n")[0]
    parser = MarkdownParser.instance
    parser.build(expr)
    expr = [lex.arg.text for lex in parser.root.finditer(lambda node : node if isinstance(node, MarkdownLatex) else None)]
    parser = LatexParser.instance
    parser.build(expr)
    value = int(expr.rhs.text)
    extract_expr = partial(extract_expr, value=value)
    verification_reward = partial(verification_reward, value=value)
    return math_verify(answer, oracle, extract_expr, verification_reward, extra_format=extra_format, **kwargs)

@default_on_error({'score' : -30})
def value_verifier(answer, oracle, **kwargs):
    from models.gpt.chat.synthetic.arithmetics import extract_expr, verification_reward, extra_format
    return math_verify(answer, oracle, extract_expr, verification_reward, extra_format=extra_format, **kwargs)

def preprocess_latex_answer(answer):
    answer = answer.replace('&amp;', '&')  # fix the &amp; in the answer
    answer_converted = convert_block_latex(answer)
    if answer_converted != answer:
        block = '$$'
        answer = answer_converted
    else:
        block = None
    return answer, block

def test_prompt_answer_pair(prompt, answer):
    # from patch.cpp import repetition_penalty
    from patch.nlp.lang import language_consistency
    rewards = (value_verifier, answer_format, language_consistency)
    return test_reward(prompt, answer, rewards)

def test():
    from std import listdir
    import json
    count = 0
    acc = 0
    for txt in listdir('models/gpt/chat/synthetic/test/'):
        with open(txt, 'r', encoding='utf-8') as file:
            if not txt.endswith('case-6.txt'):
                continue
            if txt.endswith('.jsonl'):
                for i, line in enumerate(file.readlines()):
                    # if i != 8:
                        # continue
                    print(f'processing: {txt}[{i}]')
                    obj = json.loads(line)
                    prompt = obj['prompt']
                    answer = obj['answer'][0]
                    index = answer.index('<|channel|>final<|message|>')
                    answer = answer[index:]
                    s, _ = test_prompt_answer_pair(prompt, answer)
                    acc += s > 0
                    count += 1
            else:
                print(f'processing: {txt}')
                text = file.read()
                if txt.endswith('.json'):
                    obj = json.loads(text)
                    prompt = obj['prompt']
                    answer = obj['answer'][0]
                    index = answer.index('<|channel|>final<|message|>')
                    answer = answer[index:]
                else:
                    prompt, answer = re.split(r'\nassistant\n', text)
                # if re.search(r'\b2\b', txt):
                s, _ = test_prompt_answer_pair(prompt, answer)
                acc += s > 0
                count += 1
    print(f'acc = {acc}/{count} = {acc / count:.2%}')
    exit(0)

def generate_jsonl():
    # bash run.sh models.gpt.chat.synthetic.rl.generate_jsonl
    import std
    from std import file
    task = 'chat/math'
    from patch.rlhf import RLHFEngine
    folder = f'data/{task}/'
    folder = RLHFEngine.assets + folder
    file.mkdir(folder)
    def generate_jsonl(filename, generator):
        count = 0
        with open(path := folder + f'{filename}.jsonl', mode='w') as file:
            print('path =', path)
            for messages in generator():
                print(std.json_encode({
                    "messages" : messages,
                    "training" : 0 if random.random() < 0.1 else 1,
                }), file=file)
                count += 1
        print(f'count({filename}) = {count}')
    import importlib
    for filename in (
        'arithmetics', 
        'puzzle_24',
    ):
        package = importlib.import_module('.' + '.'.join(['gpt', 'chat', 'synthetic', filename]), package='models')
        generate_jsonl(filename, lambda : package.generate_prompt())

# bash run.sh models.gpt.chat.synthetic.rl.scoring data/chat/offline/arithmetics.jsonl
def scoring(filename):
    from patch.rlhf import RLHFEngine
    import json
    data = []
    from patch.cpp import repetition_penalty
    from patch.nlp.lang import language_consistency
    rewards = (value_verifier, answer_format, repetition_penalty, language_consistency)
    with open(RLHFEngine.assets + filename, 'r') as file:
        for line in file.readlines():
            obj = json.loads(line)
            obj['reward'] = [{fn.__name__ : fn(obj['text'], answer)['score'] for fn in rewards} for answer in obj['answer']]
            obj['training'] = 0 if random.random() < 0.1 else 1
            data.append(obj)
            print(obj)
    with open(RLHFEngine.assets + filename, 'w') as file:
        for obj in data:
            print(json.dumps(obj, ensure_ascii=False), file=file)

if __name__ == '__main__':
    test()
    # generate_jsonl(True)

