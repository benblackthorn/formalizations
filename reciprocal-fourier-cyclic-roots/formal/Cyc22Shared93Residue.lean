module

public import Cyc22Shared93Arithmetic
public import Cyc22Shared93Saturation
public import Cyc22ElevenResidue
public import Cyc22PrimitiveEleven
public import Mathlib.Algebra.BigOperators.Fin

public section

open scoped BigOperators

namespace Cyc22.Shared93.Jet

open Cyc22.Eleven
variable {q : ℂ}

theorem actual (hq : IsPrimitiveRoot q 22) (i : Key) :
    W q i = (-q)^i.val := by
  have half : q^11 = -1 := by
    calc
      _ = -((-q)^11) := by ring
      _ = _ := by rw [(negative11 hq).pow_eq_one]
  have e : q^12 = -q := by rw [show 12 = 11+1 by rfl, pow_succ, half, neg_one_mul]
  rw [W, pow_mul, e]

private def bins (c : Coeff) : Bins :=
  ⟨fun i => c i.castSucc, c (Fin.last 10)⟩

private theorem bin_eval (hq : IsPrimitiveRoot q 22) (c : Coeff) :
    ev q c = (bins c).value (-q) := by
  change (∑ i : Key, W q i * (c i : ℂ)) = _
  simp only [actual hq]
  change (∑ i : Fin (10+1), (-q)^i.val * (c i : ℂ)) = _
  rw [Fin.sum_univ_castSucc]
  rfl

theorem period (hq : IsPrimitiveRoot q 22) : (∑ t : Key, W q t) = 0 := by
  simp only [actual hq]
  change (∑ i : Fin (10+1), (-q)^i.val) = 0
  rw [Fin.sum_univ_castSucc]
  exact (primitive_data (negative11 hq)).1

theorem flat (hq : IsPrimitiveRoot q 22) (c : Coeff) (hz : ev q c = 0) :
    ∀ i, c i = c (Fin.last 10) := by
  obtain ⟨geom, indep⟩ := primitive_data (negative11 hq)
  rw [bin_eval hq] at hz
  have cut := flat_of_zero (bins c) geom indep hz
  intro i
  by_cases low : i.val < 10
  · let j : Fin 10 := ⟨i.val, low⟩
    have e : i = j.castSucc := Fin.ext rfl
    rw [e]
    exact sub_eq_zero.mp (cut j)
  · have b : i.val < 11 := (show Fin 11 from i).isLt
    have e : i = Fin.last 10 := Fin.ext (show i.val = 10 by omega)
    rw [e]

theorem aug_zero (hq : IsPrimitiveRoot q 22) (c : Coeff) (hz : ev q c = 0) :
    aug c = 0 := by
  have hc : Fintype.card Key = 11 := by decide
  have he : c = fun _ => c (Fin.last 10) := funext (flat hq c hz)
  rw [he]
  simp only [aug, mass, one_mul, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  rw [show ((11 : ℕ) : Key) = 0 by decide, zero_mul]

/-- Common lift of a complex character value and a reduced augmentation. -/
@[expose] def specializes (q : ℂ) (x : ℂ) (r : Key) : Prop :=
  ∃ c : Coeff, ev q c = x ∧ aug c = r

/-- Descent relation supplied by simultaneous character and augmentation lifts. -/
@[expose] def reduction (hq : IsPrimitiveRoot q 22) : Change.Descent where
  spec := specializes q
  sub := by
    rintro _ _ _ _ ⟨c, rfl, rfl⟩ ⟨d, rfl, rfl⟩
    exact ⟨c-d, mass_sub c d (W q), mass_sub c d (fun _ => (1 : Key))⟩
  mul := by
    rintro _ _ _ _ ⟨c, rfl, rfl⟩ ⟨d, rfl, rfl⟩
    exact ⟨times c d, ev_times hq c d, aug_times c d⟩
  zero := by
    rintro _ _ ⟨c, rfl, rfl⟩ hz
    exact aug_zero hq c hz

end Cyc22.Shared93.Jet
