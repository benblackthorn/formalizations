module

import RFT31SlotQuartic
public import RFT31HalfPrinted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Lattice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

/-- Nonzero parameters satisfying the specified obstruction. -/
@[expose] def badAt (i : Fin 29) (b : Bool) (u ω : ℂ) (S : Finset Label) (a : Fin 26) :
    Set ℂ := {t | t ≠ 0 ∧ obstruction (individual i b u ω t) S a.val}

/-- Union of obstruction sets over strands, masks and target values. -/
@[expose] def unionAt (i : Fin 29) (u ω : ℂ) : Set ℂ :=
  ⋃ b : Bool, ⋃ S : Finset Label, ⋃ a : Fin 26, badAt i b u ω S a

theorem each_finite (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26)
    (i : Fin 29) (b : Bool) (S : Finset Label) (a : Fin 26) :
    (badAt i b u ω S a).Finite := by
  by_cases h : S.Nonempty ∧ S ≠ Finset.univ
  · obtain ⟨j, _, hj⟩ := twist_failure hu hw (t := 1) one_ne_zero hu le_rfl i b h.1 h.2 a.val
    have ht := mul_ne_zero one_ne_zero (pow_ne_zero j (hu.ne_zero (by decide)))
    apply (finite_level (subtotal_band hu (word i b) ω S) ht hj).subset
    rintro y ⟨hy, _, _, _, _, he⟩
    rw [as_lags hw] at he
    exact ⟨hy, he⟩
  · apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
    rintro y ⟨_, hS, hU, _⟩
    exact (h ⟨hS, hU⟩).elim

/-- Independent route: no ninth-root or other roster theorem imported. -/
theorem directly_generic : generic29 := by
  intro i u ω hu hw
  refine ⟨unionAt i u ω, Set.finite_iUnion fun b => Set.finite_iUnion fun S =>
    Set.finite_iUnion fun a => each_finite hu hw i b S a, ?_⟩
  intro t ht he b
  apply profile_fibre hu hw ht
  intro S r hs
  exact he (Set.mem_iUnion.mpr ⟨!b, Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr
    ⟨⟨r, hs.2.2.2.1⟩, ht, hs⟩⟩⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
