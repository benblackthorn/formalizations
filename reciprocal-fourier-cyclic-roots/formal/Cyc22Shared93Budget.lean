module

public import Cyc22Shared93Window

public section

namespace Cyc22.Shared93.Change

variable {I J F : Type} [DecidableEq I] [DecidableEq J] [Field F]

/-- No independent family can have more rows than available coordinates.
This only uses the same pivot elimination as the integral descent. -/
theorem budget (s : Finset I) (E : Finset J) (A : I → J → F)
    (off : ∀ i ∈ s, ∀ x, x ∉ E → A i x = 0) (hf : free s A) :
    s.card ≤ E.card := by
  induction s using Finset.induction_on generalizing E A with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨x, hx⟩ := pivot hp hf
    have ex : x ∈ E := by
      by_contra h
      exact hx (off p (Finset.mem_insert_self _ _) x h)
    have gone (i : I) (hi : i ∈ s) (y : J) (hy : y ∉ E.erase x) :
        peel A p x i y = 0 := by
      unfold peel
      by_cases h : y = x
      · subst y
        ring
      · have z : y ∉ E := fun hm => hy (Finset.mem_erase.mpr ⟨h,hm⟩)
        rw [off i (Finset.mem_insert.mpr (.inr hi)) y z,
          off p (Finset.mem_insert_self _ _) y z, mul_zero, mul_zero, sub_self]
    have fewer := ih (E.erase x) (peel A p x) gone (free_peel hp hf x hx)
    rw [Finset.card_insert_of_notMem hp]
    have size := congrArg Finset.card (Finset.insert_erase ex)
    rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)] at size
    omega

/-- Complete interpolation on a supported square family of rows. -/
theorem fill (s : Finset I) (p : I) (hp : p ∉ s) (E : Finset J)
    (sz : E.card = s.card) (A : I → J → F)
    (off : ∀ i ∈ s, ∀ x, x ∉ E → A i x = 0) (hf : free s A)
    (u : J → F) (hu : ∀ x, x ∉ E → u x = 0) :
    ∃ v, ∀ x, u x = mix s A v x := by
  let B (i : I) (x : J) := if i=p then u x else A i x
  have same (i : I) (hi : i ∈ s) (x : J) : B i x = A i x :=
    ite_eq_right (show i ≠ p from fun e => hp (e ▸ hi))
  have read (v : I → F) (x : J) : mix s B v x = mix s A v x := by
    unfold mix
    apply Finset.sum_congr rfl
    intro i hi
    rw [same i hi]
  have base : free s B := by
    intro v hv
    exact hf v (fun x => (read v x).symm.trans (hv x))
  have member : generated s p B := by
    by_contra hn
    have tight (i : I) (hi : i ∈ insert p s) (x : J) (hx : x ∉ E) : B i x = 0 := by
      rcases Finset.mem_insert.mp hi with e | h
      · subst i
        simp [B, hu x hx]
      · rw [same i h, off i h x hx]
    have bad := budget (insert p s) E B tight (new_direction hp base hn)
    rw [Finset.card_insert_of_notMem hp, sz] at bad
    omega
  obtain ⟨v,hv⟩ := member
  exact ⟨v,fun x => (show u x = B p x by simp [B]).trans ((hv x).trans (read v x))⟩

end Cyc22.Shared93.Change
