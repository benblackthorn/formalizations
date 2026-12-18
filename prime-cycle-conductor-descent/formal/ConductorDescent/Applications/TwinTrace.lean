module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.TwinEnergy
public import ConductorDescent.Applications.TwinVector

/-!
# Reading a trace equation

Read both directions of the chosen lag, then add the
three autocorrelations and the constant term.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Motion DigitCheck

open Triples

variable {w p o m k t : ℕ} {l s d : ℕ → ℕ} {u v : Coeffs} {x : ℕ → Lanes}

private theorem trace_value (h : ∀ i < 29, coeff w p o (x i) = v i) (ht : t < 14)
    (u : Coeffs) :
    (∑ i : ZMod 29, coeff w p o (plus (x ((i.val + t + 1) % 29))
      (x ((29 + i.val - (t + 1)) % 29))) * u i) = trace u v ↑(t + 1) := by
  rw [trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : t + 1 ≤ 29 + i.val := by omega
  rw [coeff, at_plus, ← coeff, ← coeff, h _ (Nat.mod_lt _ (by decide)),
    h _ (Nat.mod_lt _ (by decide)), Nat.add_assoc]
  simp only [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_sub he, Nat.cast_add,
    ZMod.natCast_self, zero_add]

theorem Law.solve (h : Law (read l p) (read s p) (read d p) u v)
    (hr : Placed (read l p) (read s p) (read d p))
    (hl : (read l p).card = 10) (hu : Signs (read l p) u)
    (hp : p < w) (ho : o < Solo.weightCard k (k / 2))
    (hx : ∀ i < 29, coeff w p o (choices w k s i) = v i) :
    Satisfies (w * Solo.weightCard k (k / 2)) (o * w + p) 11 14 (traceRow w k l s d)
      (vector (maskColumn l p) u) := by
  intro t ht
  rw [traceRow, row_value hu hl hp ho, trace_value hx ht, at_plus,
    fixed_term hr hp ho, of_energy (x := v) (fun _ hi => hx _ hi)]
  exact h _

end ConductorDescent.Twin
