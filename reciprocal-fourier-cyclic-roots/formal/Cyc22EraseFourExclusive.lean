module

public import Cyc22EraseFourHole
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

variable {q : ℂ} {w : MapKey} {p : LayerPair} {M : Finset Key} {y z : Line}
  {c a b d : Key}

theorem Signal.on_four (s : Signal q w M p y z) (i : Slots p c a b d)
    (g : Key → ℂ) :
    (∑ t : Key, z (fld t) * g t) =
      z (fld c)*g c + (z (fld a)*g a + (z (fld b)*g b + z (fld d)*g d)) := by
  have ca : c ≠ a := fun e => i.na (e ▸ i.common)
  have cb : c ≠ b := fun e => i.nb (e ▸ i.common)
  have cd : c ≠ d := fun e => i.nd (e ▸ i.common)
  calc
    _ = ∑ t ∈ p.2, z (fld t) * g t := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      rw [s.off t ht, zero_mul]
    _ = _ := by
      rw [i.short]
      simp only [Finset.sum_insert (show c ∉ ({a,b,d} : Finset Key) by simp [ca,cb,cd]),
        Finset.sum_insert (show a ∉ ({b,d} : Finset Key) by simp [i.ab,i.ad]),
        Finset.sum_insert (show b ∉ ({d} : Finset Key) by simp [i.bd]), Finset.sum_singleton]

theorem Signal.mass (s : Signal q w M p y z) (i : Slots p c a b d) :
    z (fld a) = -(z (fld c) + z (fld b) + z (fld d)) := by
  have e := s.on_four i (fun _ => 1)
  simp only [mul_one] at e
  have u : (∑ t : Key, z (fld t)) = 0 := by
    have v := s.origin
    simp only [ft,zero_mul,wave_zero,mul_one] at v
    exact v
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = z (fld c) + (z (fld a) + (z (fld b) + z (fld d))) := by ring
    _ = _ := e.symm.trans u

theorem Signal.vanish (s : Signal q w M p y z) (hq : IsPrimitiveRoot q 22)
    (i : Slots p c a b d) (all : ∀ j, z j = 0) : False := by
  have free : hole q w y z = 0 := by
    have e := s.row hq c i.common
    simpa [all] using e
  refine s.active ⟨?_,all⟩
  intro j
  have e := s.inverse hq j
  simp only [free,ft,all,mul_zero,zero_mul,Finset.sum_const_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

theorem Signal.nontrivial (s : Signal q w M p y z) (hq : IsPrimitiveRoot q 22)
    (i : Slots p c a b d) :
    ¬ (z (fld b) = 0 ∧ z (fld d) = 0 ∧ z (fld c) = 0) := by
  rintro ⟨eb,ed,ec⟩
  have ea := s.mass i
  rw [ec,eb,ed,zero_add,zero_add,neg_zero] at ea
  apply s.vanish hq i
  intro j
  by_cases u : (show Key from j) ∈ p.2
  · have hits : j = fld c ∨ j = fld a ∨ j = fld b ∨ j = fld d := short_labels i j u
    rcases hits with rfl | rfl | rfl | rfl
    · exact ec
    · exact ea
    · exact eb
    · exact ed
  · exact s.off _ u

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
