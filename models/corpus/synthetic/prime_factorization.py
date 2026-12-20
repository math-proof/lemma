import random, std
from functools import reduce

# https://en.wikipedia.org/wiki/Dixon%27s_factorization_method

class PrimeDetector:

    def __init__(self):
        self.primes = {}

    def is_prime(self, p):
        b = self.primes.get(p)
        if b is None:
            b = self.prime_test(p)
            self.primes[p] = b
        return b

    def prime_test(self, n):
        # Divide by 2 until n is odd
        if n % 2 == 0:
            if n == 2:
                return True
            else:
                return False

        # Now n must be odd, so we can skip even numbers
        for p in range(3, int(n**0.5) + 1, 2):
            if self.is_prime(p):
                if n % p == 0:
                    return False

        return True

    def prime_factors(self, n):

        factors = []

        # Divide by 2 until n is odd
        while n % 2 == 0:
            factors.append(2)
            n //= 2

        # Now n must be odd, so we can skip even numbers
        for p in range(3, int(n**0.5) + 1, 2):
            if self.is_prime(p):
                while n % p == 0:
                    factors.append(p)
                    n //= p

        # If n is still greater than 2, then n itself is a prime number
        if n > 2:
            factors.append(n)

        return factors

prime_factors = PrimeDetector().prime_factors

def generate_expr():
    # for n in range(2, 1002):
    for n in range(2, 10000):
        factors = prime_factors(n)
        assert reduce(lambda x, y: x * y, factors, 1) == n
        yield n, factors


def to_expr(n, factors, lang):
    first, *factors = factors

    if factors:
        op, = random.sample([
            '**', '^'
        ], 1)

        powers = [[first, 1]]
        for p in factors:
            if p == powers[-1][0]:
                powers[-1][1] += 1
            else:
                powers.append([p, 1])

        pow = []
        for b, e in powers:
            if e == 1:
                pow.append(str(b))
            else:
                pow.append(f'{b} {op} {e}')

        op, = random.sample([
            '*', '×'
        ], 1)

        expr = f' {op} '.join(pow)
        if random.randrange(0, 2):
            expr = f'{n} = {expr}'
    else:
        if lang == 'en':
            if random.randrange(0, 2):
                expr = f'{n} is a prime number.'
            else:
                expr = f'{n} is prime.'
        elif lang == 'cn':
            质数, = random.sample([
                '质数', '素数'
            ], 1)
            if random.randrange(0, 2):
                expr = f'{n} 是一个{质数}。'
            else:
                expr = f'{n} 是{质数}。'

    return expr


def generate_solutions():
    for n, good_answer in generate_expr():
        bad_answer = [*good_answer]
        if random.randrange(0, 2):
            if len(good_answer) > 1:
                index = random.randrange(0, len(bad_answer))
                del bad_answer[index]
            else:
                while len(bad_answer) == 1:
                    bad_answer = prime_factors(bad_answer[0] + 2)
        else:
            index = random.randrange(0, len(bad_answer))
            bad_answer.insert(index, bad_answer[index])

        lang, = random.sample([
            'en', 'cn'
        ], 1)

        yield lang, n, to_expr(n, good_answer, lang), to_expr(n, bad_answer, lang)


def generate_prompt(lang, infix, good_answer, bad_answer):
    match lang:
        case 'cn':
            计算, = random.sample([
                '质因数分解',
                '素因数分解',
            ], 1)
            if random.randrange(0, 2):
                计算 = f'请提供{计算}结果'

            prompt = f'{计算}：{infix}'

        case 'en':
            calculate = ''
            calculate, = random.sample([
                'Prime factors',
                'Integer factorization',
            ], 1)

            if random.randrange(0, 2):
                calculate = f'Please Provide the {calculate} of'
            prompt = f'{calculate}: {infix}'

    return {
        'id': 0,
        'lang': lang,
        'context': None,
        'text': prompt,
        'answer': [
            good_answer,
            bad_answer
        ],
        'label': [
            'helpful',
            'math'
        ],
        'source': [
            'prime_factors',
            'prime_factors:badcase'
        ], 
        'training': 62,
    }


def generate_reward_data():
    count = 0
    for lang, n, good_answer, bad_answer in generate_solutions():
        yield generate_prompt(lang, n, good_answer, bad_answer)
        count += 1
    print(f'in {__file__}, count(data) = {count}')


if __name__ == '__main__':
    from models.corpus.synthetic import load_data
    load_data([*generate_reward_data()], __file__)
