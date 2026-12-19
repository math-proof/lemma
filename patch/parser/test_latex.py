"""Run from the repo root with python -m unittest patch.parser.test_latex."""
import json
import unittest
from pathlib import Path

import regex as re

from .latex import (
    LatexArgsNullSeparated, LatexArgsSpaceSeparated, LatexBigOperator, LatexBracketGroup,
    LatexInfix, LatexMathOp, LatexParenthesisGroup, LatexParser, LatexSizingGroup,
    LatexUnaryFunction, LatexUnaryOperator,
)


def leaves(node):
    if node.args:
        for child in node.args:
            yield from leaves(child)
    elif str(node):
        yield str(node)


class LatexParserTest(unittest.TestCase):
    def test_implicit_product_before_sum(self):
        for factor in ("f", "f_i", "{f}_{i}", "f_i^2"):
            with self.subTest(factor=factor):
                source = factor + r" \sum x"
                product, = LatexParser().build(source).args
                self.assertIsInstance(product, LatexArgsSpaceSeparated)
                left, right = product.args
                self.assertEqual("".join(str(left).split()), factor)
                self.assertIsInstance(right, LatexBigOperator)
                self.assertEqual("".join(str(product).split()), "".join(source.split()))

    def test_sum_in_second_term(self):
        source = r"{f}_{i} {g}_{i,n} + {f}_{i} \sum\limits_{j \lt n}{g}_{i,j}"
        expr, = LatexParser().build(source).args
        self.assertEqual(str(expr.operator), "+")
        factor, summation = expr.right.args
        self.assertEqual(str(factor), "{f}_{i}")
        self.assertIsInstance(summation, LatexBigOperator)
        self.assertEqual("".join(str(expr).split()), "".join(source.split()))

    def test_explicit_product_before_sum(self):
        expr, = LatexParser().build(r"f_i \cdot \sum x").args
        self.assertEqual(str(expr.operator), r"\cdot")
        self.assertIsInstance(expr.right, LatexBigOperator)

    def test_prefix_access_and_multiplication(self):
        expr, = LatexParser().build("*x*y").args
        self.assertIsInstance(expr, LatexInfix)
        self.assertEqual(str(expr.operator), "*")
        self.assertIsInstance(expr.left, LatexUnaryOperator)
        self.assertEqual(str(expr.left), "*x")
        expr, = LatexParser().build("a+*x").args
        self.assertIsInstance(expr.right, LatexUnaryOperator)
        self.assertEqual(str(expr.right), "*x")

    def test_prefix_access_after_delimiter(self):
        for source in ("(*x)", "[*x]", r"\left\{*{x}_{:n}\right\}"):
            with self.subTest(source=source):
                group, = LatexParser().build(source).args
                access, = group.children
                self.assertIsInstance(access, LatexUnaryOperator)
                self.assertEqual(str(access.operator), "*")
                self.assertEqual("".join(str(group).split()), source)

    def test_at_is_preunary(self):
        for source in (
            "@x",
            r"{@MeasureTheory}",
            r"{{@Measure}.{map}}",
            r"{{{@MeasureTheory}.{Measure}}.{condProb}}",
        ):
            with self.subTest(source=source):
                tree = LatexParser().build(source)
                rendered = str(tree)
                self.assertEqual("".join(rendered.split()), "".join(source.split()))
                unaries = [node for node in tree.dfs() if isinstance(node, LatexUnaryOperator)]
                self.assertTrue(unaries)
                self.assertEqual(str(unaries[0].operator), "@")
                expected_name = "x" if source == "@x" else (
                    "MeasureTheory" if "MeasureTheory" in source else "Measure"
                )
                self.assertEqual(str(unaries[0].arg).strip("{}"), expected_name)
                self.assertFalse(any(
                    isinstance(node, LatexInfix) and str(node.operator) == "@"
                    for node in tree.dfs()
                ))

    def test_at_is_matmul_infix(self):
        for source in ("A @ B", "A@B", r"{A} @ {B}", r"\left(A\right) @ B"):
            with self.subTest(source=source):
                tree = LatexParser().build(source)
                rendered = str(tree)
                self.assertEqual("".join(rendered.split()), "".join(source.split()))
                infixes = [
                    node for node in tree.dfs()
                    if isinstance(node, LatexInfix) and str(node.operator) == "@"
                ]
                self.assertEqual(len(infixes), 1)
                self.assertFalse(any(
                    isinstance(node, LatexUnaryOperator) and str(node.operator) == "@"
                    for node in tree.dfs()
                ))

    def test_escaped_set_delimiters(self):
        for op in (r"\subseteq", r"\\"):
            with self.subTest(op=op):
                source = rf"\left\{{n\right\}} {op} S"
                expr, = LatexParser().build(source).args
                self.assertIsInstance(expr, LatexInfix)
                self.assertIsInstance(expr.left, LatexSizingGroup)
                self.assertEqual(list(leaves(expr.left)), [r"\left", r"\{", "n", r"\right", r"\}"])
                self.assertEqual(str(expr.operator), op)

    def test_plain_delimiters_around_sized_group(self):
        for source, op in [(r"f_{n}(t{\left(x \right)}) > g", ">"),
                           (r"f_{n}[t{\left[x \right]}] < g", "<")]:
            with self.subTest(source=source):
                expr, = LatexParser().build(source).args
                self.assertIsInstance(expr, LatexInfix)
                self.assertEqual(str(expr.operator), op)
                self.assertEqual("".join(str(expr).split()), "".join(source.split()))

    def test_fixture_round_trips(self):
        cases = sorted(Path(__file__).with_name("test").glob("case-*.txt"))
        self.assertTrue(cases)
        for path in cases:
            with self.subTest(case=path.name):
                source = path.read_text(encoding="utf-8")
                rendered = str(LatexParser().build(source))
                self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_fraction(self):
        fraction, = LatexParser().build(r"\frac{a+b}{c}").args
        command, numerator, denominator = fraction.args
        self.assertEqual(str(command), r"\frac")
        self.assertEqual(list(leaves(numerator)), ["a", "+", "b"])
        self.assertEqual(list(leaves(denominator)), ["c"])

    def test_precedence(self):
        expr, = LatexParser().build("x^2+y^2").args
        left, op, right = expr.args
        self.assertEqual(str(op), "+")
        self.assertEqual(list(leaves(left)), ["x", "^", "2"])
        self.assertEqual(list(leaves(right)), ["y", "^", "2"])

    def test_plus_stays_inside_left_after_braced_factor(self):
        # `{n}` after `\left(` is packed with `\left` into LatexArgsNullSeparated.
        # The following `+` must still bind inside `\left(...\right)`, including
        # the Stirling row whose first factor is `{\color{purple} {n}}`.
        sources = [
            r"\sum x \left({n} \begin{matrix}{n}\\{k}\end{matrix} + x\right)",
            r"\sum x \left(n \begin{matrix}{n}\\{k}\end{matrix} + x\right)",
            r"{\sum\limits_{k=0}^{{\color{purple} {n}} + 1} x^{k} \left({\color{purple} {n}} \left[\begin{matrix}{{\color{purple} {n}}}\\{k}\end{matrix}\right] + \left[\begin{matrix}{{\color{purple} {n}}}\\{k - 1}\end{matrix}\right]\right)}={{x}^{\overline{{\color{purple} {n}} + 1}}}\tag*{Eq[2]}",
            r"\left({n}\right) + x",
        ]
        for source in sources:
            with self.subTest(source=source):
                rendered = str(LatexParser().build(source))
                self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_probability_subscript_is_a_big_operator(self):
        source = r"\mathbb{P}_{θ}\left(x\right) \neq 0"
        expr, = LatexParser().build(source).args
        self.assertEqual(str(expr.operator), r"\neq")
        probability = expr.left
        self.assertIsInstance(probability, LatexBigOperator)
        subscript, event = probability.args
        self.assertIsInstance(subscript, LatexInfix)
        self.assertEqual(str(subscript.right), "{θ}")
        self.assertIsInstance(event, LatexSizingGroup)
        self.assertEqual("".join(str(expr).split()), "".join(source.split()))

        source = r"\mathop{\mathbb{E}}\limits_{x} \left(f\right) \leq 0"
        expr, = LatexParser().build(source).args
        self.assertEqual(str(expr.operator), r"\leq")
        expectation = expr.left
        self.assertIsInstance(expectation, LatexMathOp)
        self.assertIsInstance(expectation.args[-1], LatexSizingGroup)
        self.assertNotIn(r"\left", str(expectation.args[0]))
        self.assertEqual("".join(str(expr).split()), "".join(source.split()))

        source = r"\mathbb{E}_{x}\left(f\right) = 0"
        expr, = LatexParser().build(source).args
        self.assertEqual(str(expr.operator), "=")
        expectation = expr.left
        self.assertIsInstance(expectation, LatexBigOperator)
        subscript, body = expectation.args
        self.assertIsInstance(subscript, LatexInfix)
        self.assertEqual(str(subscript.right), "{x}")
        self.assertIsInstance(body, LatexSizingGroup)
        self.assertEqual("".join(str(expr).split()), "".join(source.split()))

    def test_token_after_completed_fraction_stays_in_the_document(self):
        # A finished `\frac` used to wrap the denominator brace as the next
        # token, which detached `\mathrel` and made `\right` recurse.
        sources = [
            r"\frac{f}{1} x",
            r"\frac{f}{1} \mathrel{\bigg|} s",
            r"\left(\frac{f}{1} \mathrel{\bigg|} s\right)",
            r"\mathop{\mathbb{E}}\limits_{x} \left(\frac{f{\left(x \right)}}{1} \mathrel{\bigg|} s\right)",
            r"\frac{a}{b} {x}",
        ]
        for source in sources:
            with self.subTest(source=source):
                rendered = str(LatexParser().build(source))
                self.assertEqual("".join(rendered.split()), "".join(source.split()))

        source = r"\mathop{\mathbb{E}}\limits_{x} \left(\frac{f}{1} \mathrel{\bigg|} s\right) = 0"
        expr, = LatexParser().build(source).args
        self.assertEqual(str(expr.operator), "=")
        expectation = expr.left
        self.assertIsInstance(expectation, LatexMathOp)
        self.assertIsInstance(expectation.args[-1], LatexSizingGroup)
        self.assertIn(r"\mathrel", str(expectation))

    def test_relation_stays_inside_open_left_in_integral(self):
        # `\geq` has priority 50. An open `\left|` must keep it inside the
        # absolute value, including when that group is the body of `\int\limits`.
        sources = [
            r"\int\limits_{0}^{1} x + \partial_{y} \left|y \geq Y\right|",
            r"\sum\limits_{0}^{1} x + \partial_{y} \left|y = Y\right|",
            r"\left|y \geq Y\right|",
            r"∫_{0}^{1} x",
            r"\int_{0}^{1} x",
        ]
        for source in sources:
            with self.subTest(source=source):
                rendered = str(LatexParser().build(source))
                self.assertEqual("".join(rendered.split()), "".join(source.split()))

        source = r"\int\limits_{0}^{1} x + \partial_{y} \left|y \geq Y\right|"
        integral, = LatexParser().build(source).args
        self.assertIsInstance(integral, LatexBigOperator)
        rendered = str(integral)
        self.assertIn(r"\left|", rendered)
        self.assertIn(r"\geq", rendered)
        self.assertIn(r"\right|", rendered)

        source = r"∫_{0}^{1} f"
        integral, = LatexParser().build(source).args
        self.assertIsInstance(integral, LatexBigOperator)
        self.assertEqual(str(integral.operator.left), "∫")

    def test_integral_superscript_takes_limits(self):
        source = r"\int^{⁻}\limits_{s} f"
        integral, = LatexParser().build(source).args
        self.assertIsInstance(integral, LatexBigOperator)
        rendered = str(integral)
        self.assertEqual("".join(rendered.split()), "".join(source.split()))
        self.assertIn(r"\int", rendered)
        self.assertIn(r"⁻", rendered)
        self.assertIn(r"\limits", rendered)
        self.assertEqual(len(integral.args), 2)
        operator = integral.operator
        self.assertEqual(type(operator).__name__, "LatexOperatorWithLimits")
        extended = operator.args[0]
        self.assertIsInstance(extended, LatexInfix)
        self.assertTrue(extended.is_supscript)
        self.assertEqual(str(extended.left), r"\int")

        source = r"{\int^{⁻}\limits_{s} {{π}.{prob}}\ {x}\ {a}\, {\color{blue}\partial}{{μ}.{measure}}}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_multiple_integrals_are_big_operators(self):
        for source, symbol in (
            (r"\iint\left(f\right)", r"\iint"),
            (r"\iiint f", r"\iiint"),
            ("∬ f", "∬"),
            ("∭_{D} f", "∭"),
        ):
            with self.subTest(source=source):
                integral, = LatexParser().build(source).args
                self.assertIsInstance(integral, LatexBigOperator)
                operator = integral.operator
                if isinstance(operator, LatexInfix):
                    operator = operator.left
                elif isinstance(operator, LatexArgsSpaceSeparated):
                    operator = operator.args[0]
                self.assertEqual(str(operator), symbol)
                self.assertEqual("".join(str(integral).split()), "".join(source.split()))

        source = r"\int [k<n]\left(f\right)"
        integral, = LatexParser().build(source).args
        self.assertIsInstance(integral, LatexBigOperator)
        self.assertIn("[k < n]", str(integral))
        self.assertEqual("".join(str(integral).split()), "".join(source.split()))

    def test_min_and_max_are_big_operators(self):
        for operator in (r"\min", r"\max"):
            with self.subTest(operator=operator):
                source = operator + r"\left(" + operator + r"\limits_{i} f{\left(i \right)}\right)"
                expr, = LatexParser().build(source).args
                self.assertEqual(str(expr.operator), operator)
                self.assertIsInstance(expr, LatexUnaryFunction)
                body = expr.arg.children[0]
                self.assertIsInstance(body, LatexBigOperator)
                self.assertIn(operator + r"\limits", "".join(str(body).split()))
                self.assertEqual("".join(str(expr).split()), "".join(source.split()))

                source = operator + r"\limits_{i} x"
                extremum, = LatexParser().build(source).args
                self.assertIsInstance(extremum, LatexBigOperator)
                self.assertEqual("".join(str(extremum).split()), "".join(source.split()))

                source = operator + r"\left(f, h\right)"
                extremum, = LatexParser().build(source).args
                self.assertIsInstance(extremum, LatexUnaryFunction)
                self.assertEqual("".join(str(extremum).split()), "".join(source.split()))

    def test_inf_and_sup_are_big_operators(self):
        for operator in (r"\inf", r"\sup"):
            with self.subTest(operator=operator):
                source = r"\min\left(" + operator + r"\limits_{i} f{\left(i \right)}\right)"
                expr, = LatexParser().build(source).args
                self.assertIsInstance(expr, LatexUnaryFunction)
                body = expr.arg.children[0]
                self.assertIsInstance(body, LatexBigOperator)
                self.assertIn(operator + r"\limits", "".join(str(body).split()))
                self.assertEqual("".join(str(expr).split()), "".join(source.split()))

                source = operator + r"\limits_{i} x"
                bound, = LatexParser().build(source).args
                self.assertIsInstance(bound, LatexBigOperator)
                self.assertEqual("".join(str(bound).split()), "".join(source.split()))

                source = operator + r"\left(f, h\right)"
                bound, = LatexParser().build(source).args
                self.assertIsInstance(bound, LatexBigOperator)
                self.assertEqual("".join(str(bound).split()), "".join(source.split()))

    def test_iInf_and_iSup_are_big_operators(self):
        for operator in ("⨅", "⨆"):
            with self.subTest(operator=operator):
                source = operator + r"\limits_{\substack{a}} f"
                bound, = LatexParser().build(source).args
                self.assertIsInstance(bound, LatexBigOperator)
                self.assertEqual("".join(str(bound).split()), "".join(source.split()))

                source = operator + "_{a} f"
                bound, = LatexParser().build(source).args
                self.assertIsInstance(bound, LatexBigOperator)
                self.assertEqual("".join(str(bound).split()), "".join(source.split()))

        source = r"{\mathop{{𝔼}}\limits_{x}\ f} \le {⨆\limits_{\substack{a}} {{f}\ {a}}}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_big_operator_fills_unfinished_relation_inside_brackets(self):
        # `j <` inside `[...]` under `\left(...\right)` used to leave the
        # following big operator beside the comparison. Closing `]` then
        # produced a one-argument infix and `IndexError`.
        cases = [
            (r"\left([j<\min\left(n, l\right)] x\right)", r"\min", LatexUnaryFunction),
            (r"\left([j>\max\left(n, l\right)] x\right)", r"\max", LatexUnaryFunction),
            (r"\left([j=\inf_{i} x] y\right)", r"\inf", LatexBigOperator),
            (r"\left([j+\sup_{i} x] y\right)", r"\sup", LatexBigOperator),
            (r"\left([j<\sum_{i} x] y\right)", r"\sum", LatexBigOperator),
        ]
        for source, operator, kind in cases:
            with self.subTest(source=source):
                tree = LatexParser().build(source)
                group, = tree.args
                if isinstance(group, LatexArgsSpaceSeparated):
                    group = group.args[0]
                self.assertIsInstance(group, LatexSizingGroup)
                bracket = group.args[1]
                self.assertIsInstance(bracket, LatexBracketGroup)
                comparison, = bracket.children
                self.assertIsInstance(comparison, LatexInfix)
                self.assertIsInstance(comparison.right, kind)
                self.assertIn(operator, str(comparison.right))
                self.assertEqual("".join(str(tree).split()), "".join(source.split()))

        source = r"{K^{''}}={{\left([j<\min\left(n, l + u - 1\right)]{K'}_{:,\min\left(n - 1, j + {\beta}_{i}\right)}\right)}^{{\color{magenta} T}_{0+1}}}\tag*{Eq[6]}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_three_comparisons_inside_left_delimited_group(self):
        # Three comma-separated comparisons nest three infixes. Closing the
        # inner delimiter used to leave a one-argument infix and `IndexError`.
        sources = [
            r"\left([j<n,i<n,k<m] x\right)",
            r"\left([j<{n}_{1},i<{n}_{0},k<m]\sum x\right)",
            r"\left((j<n,i<n,k<m) x\right)",
            r"\left\{[j<n,i<n,k<m]\right\}",
            r"\left([j<n,i<n,k<m,l<p] x\right)",
        ]
        for source in sources:
            with self.subTest(source=source):
                rendered = str(LatexParser().build(source))
                self.assertEqual("".join(rendered.split()), "".join(source.split()))

        source = r"\left([j<n,i<n,k<m] x\right)"
        group, = LatexParser().build(source).args
        if isinstance(group, LatexArgsSpaceSeparated):
            group = group.args[0]
        self.assertIsInstance(group, LatexSizingGroup)
        bracket = group.args[1]
        self.assertIsInstance(bracket, LatexBracketGroup)
        self.assertEqual(str(bracket.children[0].operator), "<")

    def test_colon_inside_left_lbrace(self):
        # `\left\lbrace z : T\right\rbrace` used to climb `:` onto `LatexLeft`
        # and crash with `'LatexLeft' object has no attribute 'input_priority'`.
        sources = [
            r"\left\lbrace z : \mathbb{N}\right\rbrace",
            r"\left({\left\lbrace z : \operatorname{Prod}\ {\beta}\ {\alpha}\right\rbrace}\right)",
            r"\mathord{\left({{{z}.fst}\ \colorbox{#9ff}{$\mathord{\left({\left\lbrace z : \operatorname{Prod}\ {\beta}\ {\alpha}\right\rbrace}\right)}$}\ {z}}\right)}",
            r"\forall^{ᵐ}\,{z}, {{{q}\ \colorbox{#9f9}{$\mathord{\left({{{z}.fst}\ \colorbox{#9ff}{$\mathord{\left({\left\lbrace z : \operatorname{Prod}\ {\beta}\ {\alpha}\right\rbrace}\right)}$}\ {z}}\right)}$}} = {0}",
            r"\left({\left\lbrace z \right\rbrace}\right)",
        ]
        for source in sources:
            with self.subTest(source=source):
                rendered = str(LatexParser().build(source))
                self.assertEqual("".join(rendered.split()), "".join(source.split()))

        tree = LatexParser().build(r"\left\lbrace z : \mathbb{N}\right\rbrace")
        group, = tree.args
        self.assertIsInstance(group, LatexSizingGroup)
        self.assertEqual(str(group.args[0].args[1]), r"\lbrace")
        self.assertEqual(str(group.args[-1].args[1]), r"\rbrace")

    def test_lVert_rVert_are_paired_delimiters(self):
        # `\lVert` / `\rVert` must close like `\lvert` / `\rvert`. Otherwise
        # `{\left\lVert x \right\rVert}` swallows a following `\right)` and the
        # brace is reprinted after that `\right)`.
        source = r"\left\lVert x \right\rVert"
        group, = LatexParser().build(source).args
        self.assertIsInstance(group, LatexSizingGroup)
        self.assertEqual(str(group.args[0].args[1]), r"\lVert")
        self.assertEqual(str(group.args[-1].args[1]), r"\rVert")
        self.assertEqual("".join(str(group).split()), "".join(source.split()))

        source = r"\mathord{\left({\left\lVert x \right\rVert}\right)}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))
        self.assertIn(r"\right\rVert}", rendered.replace(" ", ""))

        source = r"\colorbox{#9f9}{$\mathord{\left({\left\lVert x \right\rVert}\right)}$}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_llbracket_rrbracket_are_paired_delimiters(self):
        # `\llbracket` / `\rrbracket` must close like `\lVert` / `\rVert`.
        source = r"\left\llbracket S \right\rrbracket"
        group, = LatexParser().build(source).args
        self.assertIsInstance(group, LatexSizingGroup)
        self.assertEqual(str(group.args[0].args[1]), r"\llbracket")
        self.assertEqual(str(group.args[-1].args[1]), r"\rrbracket")
        self.assertEqual("".join(str(group).split()), "".join(source.split()))

        source = r"\mathord{\left({\left\llbracket {{S} | x} \right\rrbracket}\right)}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))
        self.assertIn(r"\right\rrbracket}", rendered.replace(" ", ""))

    def test_bar_is_binary_and_groups_comma_lists(self):
        # `|` is a binary operator. `P(a, b | c)` is `P((a, b) | c)`.
        tree = LatexParser().build(r"P(a, b | c)")
        group = next(node for node in tree.dfs() if isinstance(node, LatexParenthesisGroup))
        cond = group.children[0]
        self.assertIsInstance(cond, LatexInfix)
        self.assertEqual(str(cond.operator), "|")
        self.assertEqual("".join(str(cond.left).split()), "a,b")
        self.assertEqual("".join(str(cond.right).split()), "c")
        self.assertEqual("".join(str(tree).split()), "P(a,b|c)")

        tree = LatexParser().build(r"x = a | y = b")
        cond, = tree.args
        self.assertIsInstance(cond, LatexInfix)
        self.assertEqual(str(cond.operator), "|")
        self.assertEqual(str(cond.left.operator), "=")
        self.assertEqual(str(cond.right.operator), "=")

        source = r"\left| x \right|"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))
        group, = LatexParser().build(source).args
        self.assertIsInstance(group, LatexSizingGroup)

        source = r"|x|"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_forall_ae_is_a_quantifier(self):
        from .latex import LatexCommand, LatexQuantifier

        def operator_texts(tree):
            texts = []
            for node in tree.dfs():
                if isinstance(node, LatexQuantifier):
                    command = next(
                        child for child in node.dfs()
                        if isinstance(child, LatexCommand)
                    )
                    texts.append(command.text)
            return texts

        cases = {
            r"\forall^{ᵐ} x": ([r"\forall"], ["ᵐ"]),
            r"\forall^{\mathrm{f}} x": ([r"\forall"], ["ᶠ"]),
            r"\forall\ i : \mathbb{N},\ \forall^{ᵐ}\,{a}, a \ne 0": ([r"\forall", r"\forall"], [None, "ᵐ"]),
            r"\forall\ i,\ \forall x": ([r"\forall", r"\forall"], [None, None]),
            r"[\forall x]": ([r"\forall"], [None]),
            "∀ x": (["∀"], [None]),
            "∀ᵐ x": (["∀ᵐ"], ["ᵐ"]),
            "∀ᶠ x": (["∀ᶠ"], ["ᶠ"]),
            "∀ i, ∀ᵐ a": (["∀", "∀ᵐ"], [None, "ᵐ"]),
            "∀ᶠ n in atTop, p": (["∀ᶠ"], ["ᶠ"]),
            "∃ᵐ a ∂μ, p": (["∃ᵐ"], ["ᵐ"]),
            "∃ᶠ n in atTop, p": (["∃ᶠ"], ["ᶠ"]),
            "∀ᵐω ∂μ, ω = 0": (["∀ᵐ"], ["ᵐ"]),
            "∀ᶠn in atTop, p": (["∀ᶠ"], ["ᶠ"]),
        }
        for source, (expected_ops, expected_sups) in cases.items():
            with self.subTest(source=source):
                tree = LatexParser().build(source)
                rendered = str(tree)
                self.assertEqual("".join(rendered.split()), "".join(source.split()))
                self.assertEqual(operator_texts(tree), expected_ops)
                quantifiers = [node for node in tree.dfs() if isinstance(node, LatexQuantifier)]
                self.assertEqual([node.superscript for node in quantifiers], expected_sups)

    def test_dot_after_number_is_projection_unless_fraction(self):
        # `_.band_part` is a class method. `4.{e}` is that projection, not a float.
        tree = LatexParser().build(r"4.{e}_{6}")
        rendered = str(tree)
        self.assertEqual("".join(rendered.split()), "4.{e}_{6}")
        self.assertFalse(any(type(node).__name__ == "LatexFloat" for node in tree.dfs()))

        source = r"\tag*{$\color{red}e'_4.{e}_{6}$}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

        tree = LatexParser().build("1.2 + 3")
        expr, = tree.args
        self.assertEqual(str(expr.operator), "+")
        self.assertEqual(str(expr.left), "1.2")
        self.assertEqual("".join(str(tree).split()), "1.2+3")

        source = r"{{{n}.{band\_part}}\ {l}\ {0}}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))

    def test_right_slash_closes_left_dot(self):
        # Nested division is printed as `\left. {num} \right/ {den}`.
        source = r"\left. {1} \right/ {2}"
        tree = LatexParser().build(source)
        group = next(node for node in tree.dfs() if isinstance(node, LatexSizingGroup))
        self.assertEqual(str(group.args[0].args[1]), ".")
        self.assertEqual(str(group.args[-1].args[1]), "/")
        self.assertEqual("".join(str(tree).split()), "".join(source.split()))

        tree = LatexParser().build("a / b")
        expr, = tree.args
        self.assertIsInstance(expr, LatexInfix)
        self.assertEqual(str(expr.operator), "/")
        self.assertEqual("".join(str(tree).split()), "a/b")

        source = r"\left( a / b \right)"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))
        group, = LatexParser().build(source).args
        self.assertIsInstance(group, LatexSizingGroup)
        self.assertIsInstance(group.children[0], LatexInfix)

        source = r"\mathord{\left({\colorbox{#99f}{${\frac {{a}} {2}} ^ {\left. {1} \right/ {{1} + {x}}}$}}\right)}"
        rendered = str(LatexParser().build(source))
        self.assertEqual("".join(rendered.split()), "".join(source.split()))
        self.assertIn(r"}$}}\right)", rendered.replace(" ", ""))

    def test_tokens(self):
        for source, tokens in [
            ("x+x", ["x", "+", "x"]),
            (r"\sqrt{x}", [r"\sqrt", "x"]),
            (r"\sum_{i=1}^n x_i", [r"\sum", "_", "i", "=", "1", "^", "n", "x", "_", "i"]),
        ]:
            with self.subTest(source=source):
                self.assertEqual(list(leaves(LatexParser().build(source))), tokens)


def test_table(module=None, Rank=None, offset=0, limit=None):
    """Check display math in axiom.axiom in bounded pages."""
    from patch import MySQL

    options = dict(dictionary=True, order="user, axiom", fetch_size=64)
    if module:
        options["axiom"] = module
    else:
        options.update(offset=offset, limit=100000 if limit is None else limit)
    rows = MySQL.instance.select(["axiom", "latex"], "axiom.axiom", **options)
    stats = dict(rows=0, empty=0, formulas=0, exact=0, whitespace=0, differences=0, errors=0)
    for row in rows:
        name = row["axiom"]
        source = row["latex"].decode("utf8")
        stats["rows"] += 1
        formulas = re.findall(r'\\\[[^\n\t]+?\\\]', source)
        if not formulas:
            stats["empty"] += 1
        for i, formula in enumerate(formulas, 1):
            latex = formula[2:-2]
            stats["formulas"] += 1
            try:
                rendered = str(LatexParser().build(latex))
            except Exception as exc:
                stats["errors"] += 1
                print(name, i, repr(latex), repr(exc))
                continue
            if rendered == latex:
                stats["exact"] += 1
            elif "".join(rendered.split()) == "".join(latex.split()):
                stats["whitespace"] += 1
            else:
                stats["differences"] += 1
                print(name, i, repr(latex), "=>", repr(rendered))
            if module:
                print(rendered)
    print(stats)
    return stats


def _decode_mysql_json(value):
    if isinstance(value, (bytes, bytearray)):
        value = value.decode("utf8")
    if isinstance(value, str):
        return json.loads(value)
    return value


def _iter_lemma_latex(node):
    if isinstance(node, dict):
        latex = node.get("latex")
        if isinstance(latex, str):
            if latex:
                yield latex
        elif latex is not None:
            yield from _iter_lemma_latex(latex)
        for key, value in node.items():
            if key != "latex":
                yield from _iter_lemma_latex(value)
    elif isinstance(node, list):
        for item in node:
            yield from _iter_lemma_latex(item)


def test_table_lemma(module=None, Rank=None, offset=0, limit=None, section=None):
    """Check given/imply/proof math in axiom.lemma in bounded pages."""
    from patch import MySQL

    options = dict(dictionary=True, order="module", fetch_size=64)
    if module:
        options["module"] = module
    else:
        if section:
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", section):
                raise ValueError(f"invalid lemma section: {section!r}")
            options["where"] = f'module regexp "^{section}([.]|$)"'
        options.update(offset=offset, limit=100000 if limit is None else limit)
    rows = MySQL.instance.select(["module", "lemma"], "axiom.lemma", **options)
    stats = dict(rows=0, empty=0, formulas=0, exact=0, whitespace=0, differences=0, errors=0)
    for row in rows:
        name = row["module"]
        lemma = _decode_mysql_json(row["lemma"])
        stats["rows"] += 1
        formulas = list(_iter_lemma_latex(lemma))
        if not formulas:
            stats["empty"] += 1
        for i, latex in enumerate(formulas, 1):
            stats["formulas"] += 1
            try:
                rendered = str(LatexParser().build(latex))
            except Exception as exc:
                stats["errors"] += 1
                print(name, i, repr(latex), repr(exc))
                continue
            if rendered == latex:
                stats["exact"] += 1
            elif "".join(rendered.split()) == "".join(latex.split()):
                stats["whitespace"] += 1
            else:
                stats["differences"] += 1
                print(name, i, repr(latex), "=>", repr(rendered))
            if module:
                print(rendered)
    print(stats)
    return stats
