module

public import Cyc22TwelveCharacter
public import Cyc22TwelveDouble
import Cyc22TwelveActiveSevenGeometry

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Signed translated character away from the three exceptional residues. -/
@[expose] def pattern (h k : K) (s : K → ℂ) (z : K) : Prop :=
  (z = 0 ∨ z = h ∨ z = k) ∧
  ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
    ∀ y, y ≠ 0 → y ≠ h → y ≠ k → s y = σ * chi (y-z)

theorem actual_pattern {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ branch q 7 1)
    (r : RowFrame p.1) (c : ColumnFrame p.2) :
    ∃ z : K, pattern (c.left r.w) (c.right r.w) (c.bias r.w) z := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨hm,hf⟩ := active_seven_geometry hp
  obtain ⟨i,hi,σ,hσ,he⟩ := c.raw_paley hm hf
  refine ⟨c.toKey r.w i,c.centre hi,up σ * chi (r.w⁻¹),?_,?_⟩
  · rcases hσ with hσ | hσ <;>
      rcases chi_sign (inv_ne_zero r.unit) with h | h <;>
      simp [hσ,h,up_one,up_neg_one]
  · intro y h0 h1 h2
    have hy := c.interior r.unit h0 h1 h2
    have hn : c.fromKey r.w y ≠ i := by
      intro e
      exact hi (e ▸ hy)
    rw [c.bias_up,he _ hy,up_times hσ (fifth (sub_ne_zero.mpr hn))]
    change up σ * chi (c.fromKey r.w y - i) = _
    rw [c.rescale r.unit, mul_assoc]

theorem double_match {q : C22ProjectiveRoot} {C : Finset K} {h k : K} {s t : K → ℂ}
    (hst : ∀ y, y ≠ 0 → y ≠ h → y ≠ k → s y = t y) :
    doubled q C h k s ↔ doubled q C h k t := by
  constructor
  · rintro ⟨f,a,b,hn,hf,h0,h1,he⟩
    refine ⟨f,a,b,hn,hf,h0,h1,fun y hy ha hb => ?_⟩
    rw [← hst y hy ha hb,he y hy ha hb]
  · rintro ⟨f,a,b,hn,hf,h0,h1,he⟩
    refine ⟨f,a,b,hn,hf,h0,h1,fun y hy ha hb => ?_⟩
    rw [hst y hy ha hb,he y hy ha hb]

theorem double_neg {q : C22ProjectiveRoot} {C : Finset K} {h k : K} {s : K → ℂ}
    (hs : doubled q C h k s) : doubled q C h k (fun y => -s y) := by
  obtain ⟨f,a,b,hn,hf,h0,h1,he⟩ := hs
  refine ⟨f,-a,-b,?_,hf,?_,?_,?_⟩
  · simpa only [ne_eq,neg_eq_zero] using hn
  · rw [h1]
    ring
  · rw [h0]
    ring
  · intro y hy ha hb
    rw [he y hy ha hb]
    ring

theorem double_character (q : C22ProjectiveRoot) (C : Finset K)
    {h k z : K} {s : K → ℂ} (hp : pattern h k s z) :
    doubled q C h k s ↔ doubled q C h k (fun y => chi (y-z)) := by
  obtain ⟨_,σ,hs,he⟩ := hp
  rcases hs with rfl | rfl
  · exact double_match (by simpa only [one_mul] using he)
  · have hw : ∀ y, y ≠ 0 → y ≠ h → y ≠ k → s y = -chi (y-z) := by
      simpa only [neg_one_mul] using he
    rw [double_match (t := fun y => -chi (y-z)) hw]
    exact ⟨fun ht => by simpa only [neg_neg] using double_neg ht,fun ht => double_neg ht⟩

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
