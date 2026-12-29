module

public import RFT31A31Graph
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Algebra.Rat

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open Polynomial CyclotomicBank

theorem Path31.bank {z w η : ℂ} (h : Path31 z w η η) (m : Bank) :
    Path31 z w (value η m) (value η m) := by
  obtain ⟨P,hP,hQ⟩ := h
  refine ⟨∑ i : Slot, C (m i) * P^i.val, ?_, ?_⟩ <;>
    simp only [value, Algebra.smul_def, map_sum, map_mul, map_pow, aeval_C, hP, hQ]

theorem star_bank31 {η : ℂ} (he : η^13 = 1) (m : Bank) :
    star (value η m) = value (η^12) m := by
  have h : starRingEnd ℂ η = η^12 := by
    rw [starRingEnd_apply]
    simpa only [pow_one] using star_pair (i:=1) (j:=12) he (by decide) rfl
  change starRingEnd ℂ (value η m) = _
  simp only [value, Algebra.smul_def, map_sum, map_mul, map_pow,
    RingHom.map_rat_algebraMap, h]

theorem Path31.star_bank {z w η : ℂ} (h : Path31 z w η η)
    (he : η^13 = 1) (m : Bank) :
    Path31 z w (star (value η m)) (star (value η m)) := by
  rw [star_bank31 he]
  exact (h.pow 12).bank m

/-- The unit power applies to a single simultaneous root of unity.
Only zero identities in this common rational polynomial image are used. -/
theorem substitute31 {N a : ℕ} (hn : 0 < N) (ha : Nat.Coprime a N)
    {x y : ℂ} (move : ∀ z w : ℂ,
      (∀ t : ℂ, t^N = 1 → Path31 z w t (t^a)) → Path31 z w x y)
    (hx : x = 0) : y = 0 := by
  let : NeZero N := ⟨hn.ne'⟩
  let : NeZero (N : ℂ) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  have roots (t : ℂ) (ht : t^N = 1) : Path31 z (z^a) t (t^a) := by
    obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one ht
    refine ⟨X^i, ?_, ?_⟩
    · rw [map_pow, aeval_X, hi]
    · rw [map_pow, aeval_X, ← pow_mul, Nat.mul_comm a i, pow_mul, hi]
  exact (move z (z^a) roots).zero hn hz (hz.pow_of_coprime a ha) hx

end RFT31.OriginalSix.Pilot
