module

public import Order25WalkPull
public import Order25ShiftNormal
import Mathlib.Algebra.Field.ZMod

/-! Encode invariant row functions by their values on an anchored slice. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Walk
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets
open Shift (V project section_v insertV)
open Reversal (plain)

/-- The quadratic binomial polynomial s(s − 1)/2 over the field of five elements. -/
def bin (s : F) := (Shift.coeff s).1
theorem bin_add : ∀ s : F, bin (s+1) = bin s + s := by decide

/-- Map a scalar to the corresponding multiple of the quadratic binomial polynomial. -/
def quad : F →ₗ[F] V where
  toFun x := ⟨⟨fun s => bin s*x,by
    change bin 0*x = 0
    rw [show bin 0 = 0 by decide,zero_mul]⟩,by
    change bin 1*x = 0
    rw [show bin 1 = 0 by decide,zero_mul]⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    exact mul_add (bin s) x y
  map_smul' a x := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    change bin s*(a*x) = a*(bin s*x)
    ring

theorem at_two (x : F) : (quad x).val.val 2 = x := by
  change bin 2*x = x
  rw [show bin 2 = 1 by decide,one_mul]

/-- Shift the row function by one and restore normalization by subtracting s times w(2). -/
@[expose]
def residual (w : V) : V := project plain (slide w.val)

theorem residual_read (w : V) (s : F) :
    (residual w).val.val s = w.val.val (s+1)-w.val.val 2*s := by
  have h : w.val.val 1 = 0 := w.property
  change w.val.val (s+1)-w.val.val 1-(w.val.val (1+1)-w.val.val 1)*s = _
  rw [h,show (1:F)+1 = 2 by decide,sub_zero,sub_zero]

theorem residual_quad (x : F) : residual (quad x) = quad x := by
  apply Subtype.ext
  apply Subtype.ext
  funext s
  rw [residual_read,at_two]
  change bin (s+1)*x-x*s = bin s*x
  rw [bin_add]
  ring

theorem row_class (w : V) (h : residual w = w) : quad (w.val.val 2) = w := by
  apply Subtype.ext
  apply Subtype.ext
  funext s
  change bin s*w.val.val 2 = w.val.val s
  refine around (fun x => bin x*w.val.val 2 = w.val.val x) ?_ ?_ s
  · have z : w.val.val 0 = 0 := w.val.property
    rw [show bin 0 = 0 by decide,zero_mul,z]
  · intro x hx
    have p := residual_read w x
    rw [h] at p
    calc
      _ = bin x*w.val.val 2+w.val.val 2*x := by rw [bin_add]; ring
      _ = w.val.val x + w.val.val 2*x := by rw [hx]
      _ = w.val.val (x+1) := by rw [p,sub_add_cancel]

/-- Every quotient offset has a representative doubly reduced at s=0,1 and k=0,1. -/
theorem anchored (x : Space base) : ∃ d : F → V,
    d 0 = 0 ∧ d 1 = 0 ∧ (Gauge base).mkQ (insertV d) = x := by
  obtain ⟨u,rfl⟩ := (Gauge base).mkQ_surjective x
  let v := fun k => project plain (u k)
  let g := v 1 - v 0
  let d := fun k : F => v k - (v 0 + k • g)
  refine ⟨d,?_,?_,?_⟩
  · change v 0 - (v 0 + (0:F) • g) = 0
    rw [zero_smul,add_zero]
    exact sub_self (v 0 : V)
  · change v 1 - (v 0 + (1:F) • (v 1 - v 0)) = 0
    rw [one_smul,add_comm (v 0),sub_add_cancel (v 1 : V) (v 0)]
    exact sub_self (v 1 : V)
  · apply Eq.symm
    apply (Shift.class_iff plain _ _).mpr
    refine ⟨v 0,g,fun k => ?_⟩
    change v k - project plain (d k).val = _
    rw [section_v]
    exact sub_sub_cancel (v k : V) (v 0 + k • g)

/-- Encode a scalar function by using its value on each fibre as the quadratic row coefficient. -/
@[expose]
def encode (f : F → F) : Space base :=
  (Gauge base).mkQ (insertV (fun k => quad (f k)))

theorem all_rows {x : Space base} (hx : x ∈ held still) : ∃ f, encode f = x := by
  obtain ⟨d,h₀,h₁,rfl⟩ := anchored x
  change turn still ((Gauge base).mkQ (insertV d)) = (Gauge base).mkQ (insertV d) at hx
  rw [turn_mk] at hx
  obtain ⟨a,b,h⟩ := (Shift.class_iff plain _ _).mp hx
  have eq (k : F) : residual (d k)-d k = a + k • b := by
    have u := h k
    change project plain (slide (d (key still k)).val) - project plain (d k).val = _ at u
    rw [idle_key,section_v] at u
    exact u
  have z : residual 0 = 0 := by simpa only [map_zero] using residual_quad 0
  have ha := eq 0
  rw [h₀,z,sub_zero (0:V),zero_smul,add_zero] at ha
  have hb := eq 1
  rw [h₁,z,sub_zero (0:V),← ha,one_smul,zero_add] at hb
  have fixed (k : F) : residual (d k) = d k := by
    have p := eq k
    rw [← ha,← hb,smul_zero,zero_add] at p
    exact sub_eq_zero.mp p
  refine ⟨fun k => (d k).val.val 2,?_⟩
  have e : (fun k => quad ((d k).val.val 2)) = d :=
    funext fun k => row_class (d k) (fixed k)
  unfold encode
  rw [e]

end Order25.RowIncidence.Geometry.Walk
