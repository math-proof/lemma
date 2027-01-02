module
public import Def.StatisticalMechanics.Code.FrontierA.GrahamStableRawTokenCutReroute.Part10
public import Def.StatisticalMechanics.Code.FrontierA.GrahamStableRawTokenCutReroute.Part14
@[expose] public section


namespace StatMech.GrahamGHS.FourColor

abbrev CanonicalStableRawComponentState
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (hloop : ∀ i ∈ m, ¬ (ends i).IsDiag)
    (hjk : j ≠ k) (hkl : k ≠ l) (hk0 : k ≠ zero)
    (p : Finset I × Finset I)
    (hno : CanonicalStableRawNoOpposingCuts
      ends m j k l zero hloop hjk hkl hk0 p)
    (component : Set (CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p)) :=
  {s : CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p //
    canonicalStableRawTokenComponent
        ends m j k l zero hloop hjk hkl hk0 p hno s = component}

abbrev CanonicalStableRawComponentToken
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (hloop : ∀ i ∈ m, ¬ (ends i).IsDiag)
    (hjk : j ≠ k) (hkl : k ≠ l) (hk0 : k ≠ zero)
    (p : Finset I × Finset I)
    (hno : CanonicalStableRawNoOpposingCuts
      ends m j k l zero hloop hjk hkl hk0 p)
    (component : Set (CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p)) :=
  {token : CanonicalStableRawLeftSurplusToken
      ends m j k l zero hloop hjk hkl hk0 p //
    canonicalStableRawFullLeftTokenComponent
        ends m j k l zero hloop hjk hkl hk0 p hno token = component}

abbrev CanonicalStableRawComponentSelfState
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (hloop : ∀ i ∈ m, ¬ (ends i).IsDiag)
    (hjk : j ≠ k) (hkl : k ≠ l) (hk0 : k ≠ zero)
    (p : Finset I × Finset I)
    (hno : CanonicalStableRawNoOpposingCuts
      ends m j k l zero hloop hjk hkl hk0 p)
    (component : Set (CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p)) :=
  {s : CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p //
    canonicalStableRawTokenComponent
        ends m j k l zero hloop hjk hkl hk0 p hno s = component ∧
      s.target.1 = canonicalStableRawSelfBase
        ends m j k l zero hloop hjk hkl hk0 p s.source}

abbrev CanonicalStableRawComponentDirectState
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (hloop : ∀ i ∈ m, ¬ (ends i).IsDiag)
    (hjk : j ≠ k) (hkl : k ≠ l) (hk0 : k ≠ zero)
    (p : Finset I × Finset I)
    (hno : CanonicalStableRawNoOpposingCuts
      ends m j k l zero hloop hjk hkl hk0 p)
    (component : Set (CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p)) :=
  {s : CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p //
    canonicalStableRawTokenComponent
        ends m j k l zero hloop hjk hkl hk0 p hno s = component ∧
      s.target.1 ≠ canonicalStableRawSelfBase
        ends m j k l zero hloop hjk hkl hk0 p s.source}

end StatMech.GrahamGHS.FourColor
