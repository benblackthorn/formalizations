module

public import BHP8TurnCompact
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Constructions

import BHP8AngleOrder
import Mathlib.Topology.Separation.Hausdorff

public section

/- A fixed nonperiodic unit at the positive angle of the first letter.
   Transport the real-pair circle proof without selecting any argument. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic
open Butson.EightMoment.Rotation.Circles
open Butson.EightMoment.Rotation.Circles.Turn

/-- Cartesian coordinates of a complex unit on the real plane. -/
@[expose] def xy (z : Circle) : P := ((z : ℂ).re,(z : ℂ).im)

theorem energy (z : ℂ) : z.re^2 + z.im^2 = Complex.normSq z := by
  rw [pow_two,pow_two]; rfl

theorem on_circle (z : Circle) : On (xy z) :=
  (energy z).trans (Circle.normSq_coe z)

theorem value_xy (z : Circle) : value (xy z) = (z : ℂ) := by
  apply Complex.ext <;> simp [value,phase,xy]

theorem xy_injective : Function.Injective xy := by
  intro x y h
  apply Circle.coe_injective
  rw [← value_xy,← value_xy,h]

theorem xy_one : xy 1 = (1,0) := by simp [xy]

theorem xy_mul (x y : Circle) : xy (x*y) = times (xy x) (xy y) := by
  apply Prod.ext <;> simp [xy,times,Complex.mul_re,Complex.mul_im]; ring

theorem xy_inv (x : Circle) : xy x⁻¹ = back (xy x) := by
  unfold xy back
  rw [Circle.coe_inv_eq_conj]; simp

theorem continuous_xy : Continuous xy := by
  have c : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtypeVal
  exact (Complex.continuous_re.comp c).prodMk (Complex.continuous_im.comp c)

/-- Unit circle point with real part `-2/3` and positive imaginary part. -/
def point : Circle := ⟨⟨-2/3,First.s⟩,by
  let z : ℂ := ⟨-2/3,First.s⟩
  change z ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right]
  have h : Complex.normSq z = 1 := (energy z).symm.trans First.circle
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith only [h,norm_nonneg z]⟩

theorem point_value : (point : ℂ) = phase (-2/3) First.s := (value_xy point).symm

theorem no_period (n : ℕ) : (point : ℂ)^(n+1) ≠ 1 := by
  rw [point_value]
  obtain ⟨nz,h⟩ := phase_read First.circle
  refine nontorsion nz (Or.inl ?_) n
  rw [h]
  norm_num

theorem saturate_circle (S : Set Circle) (cl : IsClosed S) (one : 1 ∈ S)
    (mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) (inv : ∀ x ∈ S, x⁻¹ ∈ S)
    (q : ℕ) (hq : 0 < q) (hqS : point^q ∈ S) (z : Circle) : z ∈ S := by
  have g : System (xy '' S) := by
    constructor
    · exact ⟨1,one,xy_one⟩
    · rintro _ ⟨x,_,rfl⟩
      exact on_circle x
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨x*y,mul x hx y hy,xy_mul x y⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x⁻¹,inv x hx,xy_inv x⟩
  have nonret (n : ℕ) : value (xy (point^q)) ^ (n+1) ≠ 1 := by
    rw [value_xy,Circle.coe_pow,← pow_mul]
    have pos := Nat.mul_pos hq (Nat.succ_pos n)
    rw [show q*(n+1) = q*(n+1)-1+1 from (Nat.sub_add_cancel pos).symm]
    exact no_period _
  have m := Turn.all g (cl.isCompact.image continuous_xy).isClosed
    (x := xy (point^q)) ⟨_,hqS,rfl⟩ nonret (on_circle z)
  obtain ⟨x,hx,e⟩ := m
  exact xy_injective e ▸ hx

end Butson.EightMoment.PeakBridge.Cyclic
