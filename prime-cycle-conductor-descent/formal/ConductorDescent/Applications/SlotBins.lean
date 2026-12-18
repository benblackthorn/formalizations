module

public import ConductorDescent.Applications.SlotMasks
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.VanishingDigits

/-!
# Incidences in additive notation

For labels written as powers of a primitive root of the label order,
the ratio bins count directed differences of exponents.
-/

public section

namespace ConductorDescent

variable {q r : ℕ}

/-- The number of ordered pairs giving a prescribed difference. -/
@[expose]
def slotBin (u : Fin r → Fin q) (d : Fin q) : ℕ :=
  (Finset.univ.filter fun e : Fin r × Fin r => u e.1 - u e.2 = d).card

theorem slot_bin {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    {c : Fin r → ℂ} {u : Fin r → Fin q} (hu : ∀ i, c i = ζ ^ (u i).val) (d : Fin q) :
    (incidences c (ζ ^ d.val)).card = slotBin u d := by
  unfold incidences slotBin
  congr 1
  apply Finset.filter_congr
  rintro ⟨i, j⟩ _
  have he : ζ ^ (u i - u j).val = c i * star (c j) := by
    rw [hu, hu, Fin.val_sub, ← pow_eq_pow_mod _ hζ.pow_eq_one,
      show q - (u j).val + (u i).val = (u i).val + q - (u j).val by omega,
      power_difference hζ]
  rw [← he]
  exact ⟨fun h => Fin.ext (hζ.pow_inj (u i - u j).isLt d.isLt h),
    fun h => congrArg (fun a : Fin q => ζ ^ a.val) h⟩

end ConductorDescent
