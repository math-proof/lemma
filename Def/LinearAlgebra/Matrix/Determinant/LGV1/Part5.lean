module
public import Mathlib
public import Def.LinearAlgebra.Matrix.Determinant.LGV2.Part29
public import Theorem.LinearAlgebra.Matrix.Determinant.LGV1.Part2
open Finset BigOperators Matrix


@[expose] public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-!
# The Lindström-Gessel-Viennot Lemma: Part 1

This file formalizes the first part of the Lindström-Gessel-Viennot (LGV) lemma,
covering the basic definitions and counting results for lattice paths.

## Main definitions

* `LGV1.LatticePoint` - A point on the integer lattice ℤ²
* `LGV1.integerLattice` - The integer lattice as a Mathlib `Digraph`
* `LGV1.LatticePath` - A path on the integer lattice using only east (right) and north (up) steps
* `LGV1.LatticePath.stepCount` - The total number of steps in a path
* `LGV1.LatticePath.eastStepCount` - The number of east steps in a path
* `LGV1.PathTuple` - A k-tuple of lattice paths from k source vertices to k target vertices
* `LGV1.PathTuple.isNonIntersecting` - Property that no two paths share a vertex (nipat)
* `LGV1.PathTuple.isIntersecting` - Property that some two paths share a vertex (ipat)
* `LGV1.kVertex` - A k-tuple of lattice points

## Main results

* `latticePath_count` - Number of paths from (a,b) to (c,d) equals C(c+d-a-b, c-a)
  (Proposition prop.lgv.1-paths.ct)
* `lgv_two_paths` - LGV lemma for k=2: determinant equals #nipats to (B,B') - #nipats to (B',B)
  (Proposition prop.lgv.2paths.count)
* `baby_jordan_curve` - Paths from A to B' and A' to B must intersect under NW conditions
  (Proposition prop.lgv.jordan-2)
* `binom_log_concave` - C(n,k)² ≥ C(n,k-1)·C(n,k+1)
  (Corollary cor.lgv.binom-unimod)
* `lgv_k_paths` - General LGV lemma: determinant equals signed sum of nipat counts
  (Proposition prop.lgv.kpaths.count)

## References

* Source: AlgebraicCombinatorics/tex/Determinants/LGV1.tex (sec.det.comb.lgv)

## Implementation notes

We formalize lattice paths as lists of steps (east or north), rather than as sequences
of vertices. This makes it easier to work with path concatenation and step counting.

The LGV lemma relates determinants to non-intersecting lattice paths. The key insight
is a sign-reversing involution that cancels intersecting path tuples.

### Relationship with LGV2.lean

This file (LGV1.lean) and LGV2.lean both work with the integer lattice digraph, but
use different representations:

- **LGV1.lean**: Uses Mathlib's `Digraph` type and `LatticePath` (list of steps: east/north)
- **LGV2.lean**: Uses `LGV.SimpleDigraph` (custom structure with irreflexivity) and
  `SimpleDigraph.Path` (list of vertices)

The integer lattice definitions have equivalent adjacency relations:
- LGV1: `integerLattice_adj_iff p q : integerLattice.Adj p q ↔ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)`
- LGV2: `integerLattice_arc_iff u v : integerLattice.arc u v ↔ v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)`

### LatticeStep and LatticePath equivalence

Both files define a `LatticeStep` type for representing east/north steps:
- `LGV1.LatticeStep` (this file)
- `LGV.LatticeStep'` (in LGV2.lean)

These are equivalent types, with explicit conversion functions:
- `latticeStepEquiv : LatticeStep ≃ LGV.LatticeStep'`
- `latticePathToLatticePath' : LatticePath → LGV.LatticePath'`
- `latticePath'ToLatticePath : LGV.LatticePath' → LatticePath`

The duplication exists because LGV1 imports LGV2, preventing LGV2 from referencing
LGV1's definitions. Both definitions are kept compatible with trivial conversions.

LGV2.lean contains the complete weighted LGV lemma proof. This file contains the
counting case infrastructure with lattice-specific path counting results.
-/
namespace LGV1

/-!
## Counting Paths (Proposition prop.lgv.1-paths.ct)

The number of lattice paths from (a,b) to (c,d) is:
- C(c+d-a-b, c-a) if c+d ≥ a+b (i.e., d-b ≥ a-c)
- 0 if c+d < a+b

This follows from:
- Observation 1: Each path has exactly c+d-a-b steps
- Observation 2: Each path has exactly c-a east steps
- Observation 3: A path with these counts from (a,b) must end at (c,d)
-/
def pathsFromTo (a b : LatticePoint) : Set LatticePath :=
  { path | path.isPathFromTo a b }

def numPaths (a b : LatticePoint) : ℕ :=
  if a.1 ≤ b.1 ∧ a.2 ≤ b.2 then
    ((b.1 - a.1) + (b.2 - a.2)).toNat.choose (b.1 - a.1).toNat
  else 0

/-!
### Bijection between paths and subsets

The key to proving the counting formula is establishing a bijection between:
- Lattice paths from (0,0) to (m,n) with m east steps and n north steps
- Subsets S ⊆ {0, 1, ..., m+n-1} of cardinality m

The bijection: A path corresponds to choosing which m positions (out of m+n total steps)
are east steps. The subset S records exactly those positions.
-/


/-- Given a subset S ⊆ Fin(m+n), construct the path where east steps are at positions in S. -/
def pathFromSubset (m n : ℕ) (S : Finset (Fin (m + n))) : LatticePath :=
  (List.finRange (m + n)).map (fun i => if i ∈ S then LatticeStep.east else LatticeStep.north)

/-- The set of paths with exactly m east steps (as a Finset). -/
def pathsWithMEastSteps (m n : ℕ) : Finset LatticePath :=
  (Finset.univ.filter (fun S : Finset (Fin (m + n)) => S.card = m)).image (pathFromSubset m n)

/-- Given a path, extract the subset of positions where east steps occur. -/
def subsetFromPath (m n : ℕ) (path : LatticePath) (hlen : path.length = m + n) :
    Finset (Fin (m + n)) :=
  Finset.univ.filter (fun i => path[i.val]'(by omega) = LatticeStep.east)

end LGV1
