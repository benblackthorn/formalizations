module

public import ConductorDescent.Applications.RefinementValues

/-!
# Three equations for signed masks

Both squared distances give constant pooled correlations.
The difference of the two mixed correlations vanishes.
-/

public section

namespace ConductorDescent.Refinement

open Motion

/-- Constant pooled autocorrelation at all lags, including the identity. -/
@[expose]
def Flat (x y : ResidueWord) : Prop :=
  ∃ k, ∀ t, cross x x t + cross y y t = k

/-- The two norm equations and the skew equation. -/
structure Equations (x y u v : ResidueWord) : Prop where
  masks : Flat x y
  signs : Flat u v
  skewed : ∀ t, skew u x t + skew v y t = 0

variable {U V : Heights} {b c e f : Bool}

private theorem weighted (hc : Counts 4 U V) (g : ℤ → ZMod 5) (hg : g 0 = 0)
    (t : CyclicTime 29) :
    (∑ i, g ((U i - U (i * t)) % 4)) + ∑ i, g ((V i - V (i * t)) % 4) = 0 := by
  have h := hc.lags (fun x => (g x).val) (by rw [hg, ZMod.val_zero]) t
  simpa only [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val, difference] using
    (ZMod.natCast_eq_zero_iff _ 5).mpr h

private theorem energy (x : ResidueWord) (t : CyclicTime 29) :
    ∑ i, (x i - x (i * t)) ^ 2 = 2 * ((∑ i, x i ^ 2) - cross x x t) := by
  have he (i) : (x i - x (i * t)) ^ 2 =
      x i ^ 2 + x (i * t) ^ 2 - 2 * (x i * x (i * t)) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have he' := Equiv.sum_comp (Equiv.mulRight t) (fun i => x i ^ 2)
  simp only [Equiv.coe_mulRight] at he'
  rw [he', cross]
  ring

theorem flat_of_distances (x y : ResidueWord)
    (h : ∀ t, (∑ i, (x i - x (i * t)) ^ 2) + ∑ i, (y i - y (i * t)) ^ 2 = 0) :
    Flat x y := by
  refine ⟨(∑ i, x i ^ 2) + ∑ i, y i ^ 2, fun t => ?_⟩
  have he := h t
  rw [energy, energy, ← mul_add] at he
  have hz := (by decide : ∀ z : ZMod 5, 2 * z = 0 → z = 0) _ he
  rw [sub_add_sub_comm] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem skewed (hu : FourCodes U) (hs : Simple U b e) (t : CyclicTime 29) :
    skew (signedMask U b e) (parity U) t = ∑ i, turn ((U i - U (i * t)) % 4) := by
  have he := fun i => (hs.values hu i (i * t)).2.2.1
  rw [skew, cross, cross, ← Finset.sum_sub_distrib]
  simp only [he, Finset.sum_add_distrib]
  rcases b with _ | _
  · simp
  simp only [ite_true, Finset.sum_sub_distrib]
  have hh := Equiv.sum_comp (Equiv.mulRight t) (signedMask U true e)
  simp only [Equiv.coe_mulRight] at hh
  rw [hh, sub_self, add_zero]

theorem equations (hu : FourCodes U) (hv : FourCodes V) (hs : Simple U b e)
    (ht : Simple V c f) (hc : Counts 4 U V) :
    Equations (parity U) (parity V) (signedMask U b e) (signedMask V c f) := by
  constructor
  · apply flat_of_distances
    intro t
    simp only [fun i => (hs.values hu i (i * t)).1, fun i => (ht.values hv i (i * t)).1]
    exact weighted hc bit (by decide) t
  · apply flat_of_distances
    intro t
    simp only [fun i => (hs.values hu i (i * t)).2.1, fun i => (ht.values hv i (i * t)).2.1]
    exact weighted hc distance (by decide) t
  intro t
  rw [skewed hu hs, skewed hv ht]
  exact weighted hc turn (by decide) t

end ConductorDescent.Refinement
