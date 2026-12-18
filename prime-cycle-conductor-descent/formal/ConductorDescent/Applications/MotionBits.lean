module

public import ConductorDescent.Applications.MotionParity

/-!
# Recoding the low two bits of each height
-/

public section

namespace ConductorDescent.Motion

/-- No parity class in a row splits at this modulus. -/
@[expose]
def Unsplit (m : ℤ) (U : Heights) : Prop :=
  ∀ i j, U i % 2 = U j % 2 → U i % m = U j % m

/-- Codes have four possible values at each site. -/
@[expose]
def FourCodes (U : Heights) : Prop := ∀ i, 0 ≤ U i ∧ U i < 4

/-- Use the two low bits of the given function of the height. -/
@[expose]
def recode (g : ℤ → ℤ) (U : Heights) : Heights := fun i => g (U i) % 4

/-- The recoding preserves the displacements on the occupied heights. -/
@[expose]
def Compatible (g : ℤ → ℤ) (U : Heights) : Prop :=
  ∀ i j, g (U i - U j) = g (U i) - g (U j)

variable {U V : Heights} {g : ℤ → ℤ}

theorem recode_bits (g : ℤ → ℤ) (U : Heights) : FourCodes (recode g U) := by
  intro i
  unfold recode
  omega

theorem recode_odd (hg : ∀ x, g x % 2 = x % 2) (U : Heights) :
    oddSites (recode g U) = oddSites U := by
  ext i
  rw [odd_mem, odd_mem, Int.odd_iff, Int.odd_iff, recode]
  have he := hg (U (Multiplicative.ofAdd i))
  omega

private theorem recode_difference (hc : Compatible g U) (t i : CyclicTime 29) :
    difference (recode g U) t i % 4 = g (difference U t i % 0) % 4 := by
  unfold difference recode
  rw [Int.emod_zero, hc]
  omega

theorem Counts.carry (h : Counts 0 U V) (hg : g 0 = 0)
    (hu : Compatible g U) (hv : Compatible g V) :
    Counts 4 (recode g U) (recode g V) := by
  constructor
  · intro f hf
    simpa only [recode, Int.emod_zero, Int.emod_emod] using
      h.first (fun x => f (g x % 4)) (by rw [hg, Int.zero_emod, hf])
  · intro f hf
    simpa only [recode, Int.emod_zero, Int.emod_emod] using
      h.second (fun x => f (g x % 4)) (by rw [hg, Int.zero_emod, hf])
  intro f hf t
  simp_rw [recode_difference hu, recode_difference hv]
  exact h.lags (fun x => f (g x % 4)) (by rw [hg, Int.zero_emod, hf]) t

end ConductorDescent.Motion
