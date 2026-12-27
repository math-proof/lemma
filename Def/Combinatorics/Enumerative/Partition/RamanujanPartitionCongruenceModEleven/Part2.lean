/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/RamanujanPartitionCongruenceModEleven.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring
public import Def.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
public import Theorem.Finset.Enumerative.Partition.RamanujanPartitionCongruence
public import Class.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruenceModEleven
public import Instance.RamanujanElevenHomogeneous.Type.RamanujanElevenJ
public import Instance.RamanujanElevenHomogeneous.Add.Mul
public import Instance.RamanujanElevenHomogeneous.Mul.Pow
public import Instance.RamanujanElevenHomogeneous.T0.C
public import Instance.RamanujanElevenHomogeneous.T0.Type
public import Instance.RamanujanElevenHomogeneous.T0.T2
public import Instance.RamanujanElevenHomogeneous.T0.T3
public import Instance.RamanujanElevenHomogeneous.T0.T4
public import Instance.RamanujanElevenHomogeneous.T0.T5
public import Instance.RamanujanElevenHomogeneous.T0.T6
public import Instance.RamanujanElevenHomogeneous.T0.T7
public import Instance.RamanujanElevenHomogeneous.T0.T8
public import Instance.RamanujanElevenHomogeneous.T0.T9
public import Instance.RamanujanElevenHomogeneous.T0.T10
public import Instance.RamanujanElevenHomogeneous.T0.T12
public import Instance.RamanujanElevenHomogeneous.T0.T24
public import Instance.RamanujanElevenHomogeneous.T0.T21
public import Instance.RamanujanElevenHomogeneous.T0.T35
public import Instance.RamanujanElevenHomogeneous.T0.T42
public import Instance.RamanujanElevenHomogeneous.T0.T105
public import Instance.RamanujanElevenHomogeneous.T0.T140
public import Instance.RamanujanElevenHomogeneous.T0.T210
public import Instance.RamanujanElevenHomogeneous.T0.T420
public import Instance.RamanujanElevenHomogeneous.T0.T630
public import Instance.RamanujanElevenHomogeneous.T0.T840
public import Instance.RamanujanElevenHomogeneous.T0.T1260

@[expose] public section

/-!
# Ramanujan's partition congruence modulo 11

This module proves that the partition number `p(11m + 6)` is divisible by 11.
It follows Section 2 of M. D. Hirschhorn, "A short and simple proof of
Ramanujan's mod 11 partition congruence", J. Number Theory 139 (2014), 205–209.

The proof decomposes Euler's pentagonal series and Jacobi's cube series by
exponent modulo 11, verifies Hirschhorn's polynomial identity in characteristic
11, and transfers the resulting coefficient divisibility to partition numbers.
-/


namespace MetaMathlibExt

noncomputable def ramanujanElevenR3 : PowerSeries (ZMod 11) :=
  ramanujanElevenJ 0 ^ 3 * ramanujanElevenJ 3 +
    ramanujanElevenJ 0 * ramanujanElevenJ 1 ^ 3 +
    6 * (ramanujanElevenJ 0 * ramanujanElevenJ 1 * ramanujanElevenJ 3 *
      ramanujanElevenJ 10) +
    7 * (ramanujanElevenJ 1 ^ 2 * ramanujanElevenJ 6 ^ 2) +
    3 * (ramanujanElevenJ 3 * ramanujanElevenJ 6 ^ 2 * ramanujanElevenJ 10) +
    ramanujanElevenJ 6 * ramanujanElevenJ 10 ^ 3

noncomputable def ramanujanElevenR6 : PowerSeries (ZMod 11) :=
  ramanujanElevenJ 0 ^ 3 * ramanujanElevenJ 6 +
    7 * (ramanujanElevenJ 0 ^ 2 * ramanujanElevenJ 3 ^ 2) +
    6 * (ramanujanElevenJ 0 * ramanujanElevenJ 1 * ramanujanElevenJ 6 *
      ramanujanElevenJ 10) +
    ramanujanElevenJ 1 ^ 3 * ramanujanElevenJ 3 +
    3 * (ramanujanElevenJ 1 * ramanujanElevenJ 3 ^ 2 * ramanujanElevenJ 10) +
    ramanujanElevenJ 6 ^ 3 * ramanujanElevenJ 10

noncomputable def ramanujanElevenR8 : PowerSeries (ZMod 11) :=
  3 * (ramanujanElevenJ 0 * ramanujanElevenJ 1 ^ 2 * ramanujanElevenJ 6) +
    6 * (ramanujanElevenJ 0 * ramanujanElevenJ 3 * ramanujanElevenJ 6 *
      ramanujanElevenJ 10) +
    ramanujanElevenJ 0 * ramanujanElevenJ 10 ^ 3 +
    7 * (ramanujanElevenJ 1 ^ 2 * ramanujanElevenJ 3 ^ 2) +
    ramanujanElevenJ 1 * ramanujanElevenJ 6 ^ 3 +
    ramanujanElevenJ 3 ^ 3 * ramanujanElevenJ 10

noncomputable def ramanujanElevenR9 : PowerSeries (ZMod 11) :=
  3 * (ramanujanElevenJ 0 ^ 2 * ramanujanElevenJ 3 * ramanujanElevenJ 6) +
    7 * (ramanujanElevenJ 0 ^ 2 * ramanujanElevenJ 10 ^ 2) +
    ramanujanElevenJ 0 * ramanujanElevenJ 3 ^ 3 +
    6 * (ramanujanElevenJ 1 * ramanujanElevenJ 3 * ramanujanElevenJ 6 *
      ramanujanElevenJ 10) +
    ramanujanElevenJ 1 ^ 3 * ramanujanElevenJ 6 +
    ramanujanElevenJ 1 * ramanujanElevenJ 10 ^ 3

noncomputable def ramanujanElevenR10 : PowerSeries (ZMod 11) :=
  ramanujanElevenJ 0 ^ 3 * ramanujanElevenJ 10 +
    6 * (ramanujanElevenJ 0 * ramanujanElevenJ 1 * ramanujanElevenJ 3 *
      ramanujanElevenJ 6) +
    3 * (ramanujanElevenJ 0 * ramanujanElevenJ 1 * ramanujanElevenJ 10 ^ 2) +
    ramanujanElevenJ 1 * ramanujanElevenJ 3 ^ 3 +
    ramanujanElevenJ 3 * ramanujanElevenJ 6 ^ 3 +
    7 * (ramanujanElevenJ 6 ^ 2 * ramanujanElevenJ 10 ^ 2)

end MetaMathlibExt
