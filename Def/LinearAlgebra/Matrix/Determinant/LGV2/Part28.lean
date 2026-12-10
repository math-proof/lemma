module
public import Mathlib
public import Theorem.LinearAlgebra.Matrix.Determinant.LGV2.Part24
open Finset BigOperators Matrix


public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-!
# The Lindström-Gessel-Viennot Lemma: Weighted and Generalized Versions

This file formalizes the weighted version of the LGV lemma and related results,
following Section "The weighted version ... The nonpermutable case" (sec.det.comb.lgv)
of the Algebraic Combinatorics notes.

## Main definitions

* `LGV.SimpleDigraph`: A digraph structure with no self-loops (irreflexive adjacency)
* `LGV.SimpleDigraph.toDigraph`: Conversion to Mathlib's `Digraph` type
* `LGV.ArcWeight`: A weight function on arcs of a digraph
* `LGV.pathWeight`: The weight of a path (product of arc weights)
* `LGV.pathTupleWeight`: The weight of a path tuple (product of path weights)
* `LGV.pathWeightMatrix`: The matrix of sums of path weights between source/target vertices
* `LGV.catalanHankelMatrix`: The Hankel matrix of Catalan numbers

## Main results

* `LGV.lgv_weighted_lattice`: LGV lemma, lattice weight version (Theorem thm.lgv.kpaths.wt)
* `LGV.lgv_weighted_digraph`: LGV lemma, digraph weight version (Theorem thm.lgv.kpaths.wt-dg)
* `LGV.lgv_nonpermutable`: LGV lemma, nonpermutable lattice weight version
    (Corollary cor.lgv.kpaths.wt-np)
* `LGV.binom_det_nonneg`: Determinant of binomial coefficient matrix is nonnegative
    (Corollary cor.lgv.binom-det-nonneg)
* `LGV.catalan_hankel_det`: Hankel determinant of Catalan numbers equals 1
    (Corollary cor.lgv.catalan-hankel-det-0)
* `LGV.catalan_hankel_det_zero` through `LGV.catalan_hankel_det_seven`: Base cases proved
    by computation

## References

* Source: AlgebraicCombinatorics/tex/Determinants/LGV2.tex
* [Lindström, *On the vector representations of induced matroids*][Lindstrom73]
* [Gessel-Viennot, *Binomial determinants, paths, and hook length formulae*][GesVie85]

## Implementation notes

We formalize the LGV lemma for general path-finite acyclic digraphs, with the integer
lattice ℤ² as a special case. The key construction is a sign-reversing involution
on intersecting path tuples that exchanges tails at the first intersection point.

The nonpermutable case applies when the source and target vertices are "sorted" in
a way that prevents non-identity permutations from having non-intersecting path tuples.

For the Catalan Hankel determinant, we use Mathlib's `catalan` function and prove
the base cases (k = 0, 1, ..., 7) by direct computation using `native_decide`.
The general theorem uses the LGV lemma with Dyck paths.

### Relationship with LGV1.lean

This file (LGV2.lean) and LGV1.lean both work with the integer lattice digraph, but
use different representations:

- **LGV1.lean**: Uses Mathlib's `Digraph` type and `LatticePath` (list of steps: east/north)
- **LGV2.lean**: Uses `LGV.SimpleDigraph` (custom structure with irreflexivity) and
  `SimpleDigraph.Path` (list of vertices)

The integer lattice definitions have equivalent adjacency relations, proven by
`integerLattice_arc_iff` and `integerLattice_toDigraph_adj_iff`. The conversion
`SimpleDigraph.toDigraph` allows transferring results between the two representations.

This file contains the complete weighted LGV lemma proof. LGV1.lean contains the
counting case infrastructure with lattice-specific path counting results.
-/
namespace LGV

variable {V : Type*} [DecidableEq V] {K : Type*} [CommRing K]

variable {V : Type*} [DecidableEq V]

/-- The bijection between LatticePath' and SimpleDigraph.Path starting at a fixed point.
    
    This establishes that the two path representations are equivalent, which is the key
    step needed to bridge LGV1.lean's counting results with LGV2.lean's weighted results. -/
@[expose] noncomputable def latticePath'Equiv (start : ℤ × ℤ) :
    LatticePath' ≃ { p : SimpleDigraph.Path integerLattice // p.start = start } where
  toFun path := ⟨LatticePath'.toPath path start, LatticePath'.toPath_start path start⟩
  invFun p := pathToLatticePath' p.val
  left_inv path := by
    have h := LatticePath'.toPath_injective start
    apply h
    simp only [LatticePath'.toPath, pathToLatticePath']
    apply SimpleDigraph.Path.ext_vertices'
    have := verticesToSteps'_toVertices (LatticePath'.toVertices path start) 
      (LatticePath'.toVertices_nonempty path start) (LatticePath'.toVertices_arcs_valid path start)
    simp only [LatticePath'.toVertices_head] at this
    exact this
  right_inv p := by
    have hstart : p.val.start = start := p.property
    apply Subtype.ext
    simp only [LatticePath'.toPath, pathToLatticePath']
    apply SimpleDigraph.Path.ext_vertices'
    have := verticesToSteps'_toVertices p.val.vertices p.val.nonempty p.val.arcs_valid
    simp only [SimpleDigraph.Path.start] at this hstart
    rw [hstart] at this
    exact this

end LGV
