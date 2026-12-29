module

public import Cyc22PrimeChannels

/-!
# Coefficient recovery by triangular divided differences on distinct sites
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The constant coefficient is first. A formal bound n−1 is simply a
list of length n; trailing zero coefficients are harmless. -/
@[expose] def atList : List F → F → F
  | [], _ => 0
  | a :: v, x => a+x*atList v x

private def slopes (y : F) : List F → List F
  | [] => []
  | a :: v => atList (a :: v) y :: slopes y v

private theorem length_slopes (y : F) (v : List F) : (slopes y v).length = v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [slopes,List.length_cons,ih]

private theorem subtract (y x : F) (a : F) (v : List F) :
    atList (a :: v) x - atList (a :: v) y = (x-y)*atList (slopes y v) x := by
  induction v generalizing a with
  | nil => simp [atList,slopes]
  | cons b w ih =>
    change (a+x*atList (b :: w) x)-(a+y*atList (b :: w) y) =
      (x-y)*(atList (b :: w) y+x*atList (slopes y w) x)
    rw [sub_eq_iff_eq_add.mp (ih b)]
    ring

private theorem invert (y : F) (v : List F) (h : ∀ a ∈ slopes y v, a = 0) :
    ∀ a ∈ v, a = 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [slopes] at h
    have hv : atList v y = 0 := by
      cases v with
      | nil => rfl
      | cons b w => exact h _ (by simp [slopes])
    have ha : atList (a :: v) y = 0 := h _ (by simp)
    rw [atList,hv,mul_zero,add_zero] at ha
    have hw := ih (fun d hd => h d (List.mem_cons.mpr (.inr hd)))
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ha
    · exact hw d hd

/-- This is applied at lengths 5, 6 and 9, not to an actual list of masks. -/
theorem erase_coeff (n : ℕ) {T : Finset F} (v : List F)
    (hv : v.length = n) (hn : n ≤ T.card)
    (he : ∀ x ∈ T, atList v x = 0) : ∀ a ∈ v, a = 0 := by
  induction n generalizing v T with
  | zero =>
    cases v with
    | nil => simp
    | cons a v => simp at hv
  | succ n ih =>
    cases v with
    | nil => simp at hv
    | cons a v =>
      have hs : v.length = n := Nat.succ.inj hv
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      have hz (x : F) (hx : x ∈ T.erase y) : atList (slopes y v) x = 0 := by
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
        have e := subtract y x a v
        rw [he x hm,he y hy,sub_self] at e
        exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hne)
      have hm := ih (T := T.erase y) (slopes y v) ((length_slopes y v).trans hs)
        (by rw [Finset.card_erase_of_mem hy]; omega) hz
      have ha : atList v y = 0 := by
        cases v with
        | nil => rfl
        | cons b w => exact hm _ (by rw [slopes]; simp)
      have hb := he y hy
      rw [atList,ha,mul_zero,add_zero] at hb
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hb
      · exact invert y v hm d hd

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
end
