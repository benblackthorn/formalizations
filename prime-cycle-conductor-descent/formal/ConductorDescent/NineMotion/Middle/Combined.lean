module

public import ConductorDescent.NineMotion.Middle.Shape

/-!
# Keeping the time coordinates and the twenty-eight weighted sums together

The last fourteen directions are the negatives of the first
fourteen, in the same order. Each input coordinate contributes
to all directions by a single scalar multiplication.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open Lanes Finset

/-- Positive representatives followed by their negatives. -/
@[expose] def frequency (k : ℕ) : Site :=
  if k < 14 then lag k else -lag (k-14)

theorem frequency_ne {k : ℕ} (hk : k < 28) : frequency k ≠ 0 := by
  rw [frequency]
  split
  · exact lag_ne (by assumption)
  exact neg_ne_zero.mpr (lag_ne (by omega))

/-- Contribution at time i to the 28 weighted sums and the time histogram. -/
@[expose] def column (i : ℕ) : ℤ := OddCatalog.small (fun t =>
  (2:ℤ)^(28*22) * 2^(t*6) + addUp (fun k =>
    2^(k*22) * kernel (frequency k * t)) 28) i

/-- A proposed time profile, its weighted sums and the size of the third mask. -/
@[expose] def target (r b c : ℕ) : ℕ :=
  (addUp (fun i => (5 * Catalogue.coordinate r ((b*i)%29) + Catalogue.mass r) * column i)
    29 + 2^(28*22) * (2^174 * (c:ℤ))).toNat

/-- Weighted sum at frequency k for profile r dilated by d. -/
@[expose] def spectrum (r : ℕ) (d : Site) (k : ℕ) : ℤ :=
  energy (pooled r d) (frequency k)

/-- Time coordinate i of profile r after dilation by d and conversion to the pooled counts. -/
@[expose] def signal (r : ℕ) (d : Site) (i : ℕ) : ℤ := pooled r d i

private theorem transform (r b : ℕ) :
    addUp (fun i => (5 * Catalogue.coordinate r ((b*i)%29) + Catalogue.mass r) * column i)
      29 = word 28 22 (spectrum r b) + 2^(28*22) * word 29 6 (signal r b) := by
  have hc (i : ℕ) : column i = (2:ℤ)^(28*22) * 2^(i*6) +
      word 28 22 (fun k => kernel (frequency k * i)) := by
    rw [column,OddCatalog.small_eq,addUp_sum]
    rfl
  have hb (i : ℕ) : 5 * Catalogue.coordinate r ((b*i)%29) + Catalogue.mass r =
      signal r (b : Site) i := by
    rw [signal,pooled,rotate,Catalogue.model,← Nat.cast_mul,ZMod.val_natCast]
  simp only [addUp_sum,hc,hb,mul_add,sum_add_distrib,times,total]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply word_congr
    intro k _
    rw [spectrum,energy,← addUp_sites,addUp_sum]
    rfl
  rw [word]
  have swap (x y z : ℤ) : x * (y * z) = z * (y * x) := by ac_rfl
  exact sum_congr rfl fun _ _ => swap _ _ _

theorem target_eq (r b c : ℕ) :
    target r b c =
      (word 28 22 (spectrum r b) +
        2^(28*22) * (word 29 6 (signal r b) + 2^174 * (c:ℤ))).toNat := by
  rw [target,transform,mul_add,add_assoc]

end ConductorDescent.NineMotion.Middle.Pairs
