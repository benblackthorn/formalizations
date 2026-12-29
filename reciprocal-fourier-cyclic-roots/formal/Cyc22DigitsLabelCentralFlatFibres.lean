module

public import Cyc22DigitsLabelCentralFlatTwoWay
import Mathlib.Analysis.Complex.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign entry scale scale_ne scale_conj real_sign separate
  rectangle eliminate FullPair Sides)
open scoped ComplexConjugate
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {a h x s t y z : F} {U V : Shore} {X C D : Keys}

/-- Character sign of the displacement from the first residue to the second. -/
abbrev hit := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits.Center.tone
/-- Equality of the two signs read from a common site. -/
abbrev diagonal (y z x : F) : Prop := hit x y = hit x z
/-- Matching condition on the two signs at a pair of endpoints. -/
abbrev same (y z x s : F) : Prop :=
  (hit x y = hit s y ∧ hit x z = hit s z) ∨ (diagonal y z x ∧ diagonal y z s)

theorem same_self (y z s : F) : same y z s s := .inl ⟨rfl,rfl⟩

theorem entry_ne (q : C22ProjectiveRoot) (ha : a ≠ 0) (x y : F) :
    entry q a x y ≠ 0 := by
  intro he
  have ht := separate (scale_ne q ha) (scale_conj q a) (real_sign (y-x))
    (map_one (starRingEnd ℂ)) (sub_eq_zero.mp he)
  exact one_ne_zero ht.2

private theorem rectangle_cases {A B C D : ℂ}
    (hs : A+D = B+C) (hm : A*D = B*C) :
    (A = C ∧ B = D) ∨ (A = B ∧ C = D) := by
  have h : (A-B)*(A-C) = 0 := by
    calc
      _ = A*((A+D)-(B+C)) + (B*C-A*D) := by ring
      _ = 0 := by rw [hs,hm]; ring
  rcases mul_eq_zero.mp h with h₀|h₀
  · have he := sub_eq_zero.mp h₀
    rw [he] at hs
    exact .inr ⟨he,(add_left_cancel hs).symm⟩
  · have he := sub_eq_zero.mp h₀
    rw [he,add_comm B C] at hs
    exact .inl ⟨he,(add_left_cancel hs).symm⟩

theorem entries_iff (q : C22ProjectiveRoot) (ha : a ≠ 0) (x s y z : F) :
    entry q a x y * entry q a s z = entry q a x z * entry q a s y ↔ same y z x s := by
  constructor
  · intro h
    exact rectangle_cases (rectangle ha h).1 (rectangle ha h).2
  · change _ → (scale q a * hit x y - 1) * (scale q a * hit s z - 1) =
      (scale q a * hit x z - 1) * (scale q a * hit s y - 1)
    rintro (⟨h₀,h₁⟩|⟨h₀,h₁⟩)
    · rw [h₀,h₁,mul_comm]
    · unfold diagonal at h₀ h₁
      rw [h₀,h₁]

theorem entry_test (q : C22ProjectiveRoot) (ha : a ≠ 0) (x s y z : F) :
    entry q a x y * entry q a s z + entry q a x z * (-entry q a s y) = 0 ↔
      same y z x s := by
  rw [mul_neg,← sub_eq_add_neg,sub_eq_zero,entries_iff q ha]

theorem pair_test (q : C22ProjectiveRoot) (ha : a ≠ 0) (s t y z : F) :
    FullPair q a {s,t} y z ↔ same y z t s := by
  constructor
  · rintro ⟨u,v,hn,he⟩
    exact (entries_iff q ha _ _ _ _).mp (eliminate hn
      (he t (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (he s (Finset.mem_insert_self _ _)))
  · intro hs
    refine ⟨entry q a s z,-entry q a s y,fun h => entry_ne q ha _ _ h.1,?_⟩
    intro x hx
    apply (entry_test q ha _ _ _ _).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact same_self _ _ _
    · exact hs

theorem gate_iff (hu : U.card = 11) (hv : V.card = 11) (hf : Fits (U,V))
    (hX : Sides U X {y,z}) (hC : Sides V C D) (p : Transversal C D h a)
    (hyz : y ≠ z) (ht : Xᶜ = {s,t}) :
    (c22OrderedFourierMinor q U V).rank = 10 ↔ same y z t s := by
  rw [grid_iff hu hv hf hX hC p hyz,ht,pair_test q p.paint.unit]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
