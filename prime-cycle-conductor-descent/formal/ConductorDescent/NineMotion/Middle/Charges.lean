module

public import ConductorDescent.NineMotion.Middle.Combined

/-!
# Required weighted tests for a chosen first size

For each catalogue profile retain all nonzero dilations
and all compatible size assignments. Equal targets coming
from two dilations of one profile need only be tested once.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open Triples

/-- Candidate sizes of the two masks still to be chosen. -/
@[expose] def sizes : List (ℕ × ℕ) := [(4,5),(4,10),(5,5),(5,9),(5,10)]

/-- Targets from catalogue indices below r, using compatible sizes and all nonzero dilations. -/
@[expose] def required (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | r+1 => (sizes.flatMap fun p =>
    if compatible a p.1 p.2 r then
      ((List.range 28).map fun k => target r (k+1) p.1).eraseDups
    else []) ++ required a r

variable {i r : ℕ} {d : Site} {T U V : Mask}

theorem Match.required_mem (h : Match i r d T U V) {n : ℕ} (hr : r < n) :
    target r d.val U.card ∈ required (count i) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [required,List.mem_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hn|rfl
    · exact Or.inr (ih hn)
    apply Or.inl
    have hs : (U.card,V.card) ∈ sizes := by
      have hh := h.other
      simp only [allowed] at hh
      simp only [sizes,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
      omega
    refine List.mem_flatMap.mpr ⟨_,hs,?_⟩
    simp only [h.layout,↓reduceIte,List.mem_eraseDups]
    have hx := d.val_lt
    have hd : d.val ≠ 0 := fun he => h.nonzero (by
      simpa [he] using (ZMod.natCast_zmod_val d).symm)
    exact List.mem_map.mpr ⟨d.val-1,List.mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d.val)]⟩

/-- Compute a candidate list. Equality with the required list is checked later. -/
@[expose] def suggest (entries : List Nat) (a : Nat) : List Nat := Id.run do
  let q := (delta% kernelCoefficients).toArray
  let mut cols : Array Int := #[]
  for i in [:29] do
    let mut w : Int := 2^(616+6*i)
    for j in [:28] do
      let k := if j < 14 then j+1 else 42-j
      w := w + 2^(22*j) * q.getD ((k*i)%29) 0
    cols := cols.push w
  let mut out := #[]
  for x in entries.reverse do
    let m : Int := x%32
    let mut v : Array Int := #[3]
    let mut total := 3
    for i in [:28] do
      let k : Int := Int.ofNat ((x >>> (5+3*i))%8)-2
      v := v.push k
      total := total+k
    for (c,e) in [(4,5),(4,10),(5,5),(5,9),(5,10)] do
      if m == Int.ofNat (a+5+c+e) &&
          Int.ofNat (a*a+25+5*a+c*c+e*e+c*e) == 5*total+29*(m-15) then
        let mut group := #[]
        for b in [1:29] do
          let mut w : Int := 2^790 * Int.ofNat c
          for i in [:29] do
            w := w + (5*v.getD (b*i%29) 0+m) * cols.getD i 0
          if !group.contains w.toNat then group := group.push w.toNat
        out := out ++ group
  return out.toList

end ConductorDescent.NineMotion.Middle.Pairs
