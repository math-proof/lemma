module
public import Def.MetaMathlibExt.ListAc_Tpl
public import Def.MetaMathlibExt.ListProdProdFinS3ProdIntS
public import Def.ListFin3.ProdIntS.Nat.Nat
@[expose] public section


namespace MetaMathlibExt

def ac_closedCheck : Bool :=
  ac_T.all (fun t =>
    let o0 := ac_opts false t.1.1
    let o1 := ac_opts false t.1.2.1
    let o2 := ac_opts false t.1.2.2.1
    let o3 := ac_opts false t.1.2.2.2
    o0.all (fun a0 => o1.all (fun a1 => o2.all (fun a2 =>
      let v1 : ℤ × ℤ × ℤ :=
        (t.2.1.1 - a0.2.1 + 2 * a1.2.1 - a2.2.1,
         t.2.1.2.1 - a0.2.2.1 + 2 * a1.2.2.1 - a2.2.2.1,
         t.2.1.2.2 - a0.2.2.2 + 2 * a1.2.2.2 - a2.2.2.2)
      let w1 := ac_adjMul v1
      if w1.1 % 36 = 0 ∧ w1.2.1 % 36 = 0 ∧ w1.2.2 % 36 = 0 then
        o3.all (fun a3 =>
          match ac_parent t (a0, a1, a2, a3) with
          | none => true
          | some p => ac_T.contains p)
      else true))))

def ac_zeroCheck : Bool :=
  ac_zeroTemplates.all (fun t =>
    let o0 := ac_opts true t.1.1
    let o1 := ac_opts true t.1.2.1
    let o2 := ac_opts true t.1.2.2.1
    let o3 := ac_opts true t.1.2.2.2
    o0.all (fun a0 => o1.all (fun a1 => o2.all (fun a2 =>
      let v1 : ℤ × ℤ × ℤ :=
        (t.2.1.1 - a0.2.1 + 2 * a1.2.1 - a2.2.1,
         t.2.1.2.1 - a0.2.2.1 + 2 * a1.2.2.1 - a2.2.2.1,
         t.2.1.2.2 - a0.2.2.2 + 2 * a1.2.2.2 - a2.2.2.2)
      let w1 := ac_adjMul v1
      if w1.1 % 36 = 0 ∧ w1.2.1 % 36 = 0 ∧ w1.2.2 % 36 = 0 then
        o3.all (fun a3 =>
          match ac_parent t (a0, a1, a2, a3) with
          | none => true
          | some p => ac_T.contains p)
      else true))))

def ac_baseCheck : Bool :=
  (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
    let u := ac_hImg a ++ ac_hImg b
    (List.range 12).all (fun p0 => (List.range 12).all (fun p1 =>
      (List.range 12).all (fun p2 => (List.range 12).all (fun p3 =>
        if p0 ≤ p1 ∧ p1 ≤ p2 ∧ p2 ≤ p3 ∧ p0 ≤ 5 ∧ 1 ≤ p3 - p0 ∧ p3 - p0 ≤ 5 then
          let q01 := List.ac_pu u p0 p1
          let q12 := List.ac_pu u p1 p2
          let q23 := List.ac_pu u p2 p3
          let t : ac_Tpl := ((u.getD p0 0, u.getD p1 0, u.getD p2 0, u.getD p3 0),
            ((q12.1 - q01.1, q12.2.1 - q01.2.1, q12.2.2 - q01.2.2),
             (q23.1 - q12.1, q23.2.1 - q12.2.1, q23.2.2 - q12.2.2)))
          !(ac_T.contains t)
        else true))))))

def ac_noaaCheck : Bool :=
  (List.finRange 3).all (fun a => (List.finRange 3).all (fun b =>
    [false, true].all (fun c => [false, true].all (fun c' =>
      let u := (if c then ac_hAlt a else ac_hImg a) ++
               (if c' then ac_hAlt b else ac_hImg b)
      (List.range 10).all (fun i =>
        decide (¬ (u.getD i 0 = u.getD (i + 1) 0 ∧
                   u.getD (i + 1) 0 = u.getD (i + 2) 0)))))))

end MetaMathlibExt
