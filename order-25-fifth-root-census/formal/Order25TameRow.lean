module

public import Order25ShiftTriangle
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Order25ShiftNormal
import Mathlib.Algebra.Field.ZMod

/-! Parametrize the fixed phase classes by triples of invariant row coordinates. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.TameRow
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Cycles (v)
open Offsets

/-- The five keys are untouched; R acts within each original row fibre.
The range of put is the row-invariant part, and av kills each physical line. -/
structure Frame (L : Labels) (A : Type) [AddCommGroup A] [Module F A] where
  /-- The linear action within each fibre on functions anchored at zero. -/
  R : W →ₗ[F] W
  /-- The inclusion of invariant coordinates as fixed row functions. -/
  put : A →ₗ[F] W
  /-- Recover the invariant coordinates by averaging four iterates, annihilating every direction. -/
  av : W →ₗ[F] A
  /-- The eigenvalue of the row operator on the normalized direction of each fibre. -/
  weight : F → F
  eigen (k : F) : R (v (L k)) = weight k • v (L k)
  kills (k : F) : av (v (L k)) = 0
  recover (x : A) : av (put x) = x
  still (x : A) : R (put x) = put x
  mean (w : W) : put (av w) = (4:F)⁻¹ • (w + R w + R (R w) + R (R (R w)))

variable {A : Type} [AddCommGroup A] [Module F A] {L : Labels}
variable (S : Frame L A)

/-- Apply the same linear row operator to the anchored function on each fibre. -/
@[expose]
def actRows : (F → W) →ₗ[F] (F → W) where
  toFun d k := S.R (d k)
  map_add' x y := funext fun k => map_add S.R (x k) (y k)
  map_smul' a x := funext fun k => map_smul S.R a (x k)

theorem allowed (d : F → W) (hd : d ∈ Gauge L) :
    actRows S d ∈ Gauge L := by
  obtain ⟨f,g,h,eq⟩ := (relation L d).mp hd
  refine (relation L _).mpr ⟨S.R f,S.R g,fun k => h k * S.weight k,?_⟩
  intro k
  change S.R (d k) = S.R f + k • S.R g - (h k * S.weight k) • v (L k)
  rw [eq k,map_sub,map_add,map_smul,map_smul,S.eigen,mul_smul]

/-- The action of the row operator on offsets modulo changes of gauge. -/
@[expose]
def actor : Space L →ₗ[F] Space L := descend L (actRows S) (allowed S)
/-- Phase classes invariant under the row operator with every fibre label fixed. -/
abbrev Stationary := fixed L (actor S)

/-- Embed each fibre value as a row function invariant under the operator. -/
@[expose]
def remit : (F → A) →ₗ[F] (F → W) where
  toFun d k := S.put (d k)
  map_add' x y := funext fun k => map_add S.put (x k) (y k)
  map_smul' a x := funext fun k => map_smul S.put a (x k)

/-- Form a fixed phase class from three invariant coefficients in the binomial expansion. -/
def realize : (A × A × A) →ₗ[F] Space L :=
  (Gauge L).mkQ.comp ((remit S).comp (Shift.panel 1))

theorem readout (x : A × A × A) :
    realize S x = (Gauge L).mkQ (remit S (Shift.panel 1 x)) := by rfl

theorem included (x : A × A × A) : realize S x ∈ Stationary S := by
  change actor S (realize S x) = realize S x
  unfold actor
  rw [readout,descend_mk]
  apply congrArg (Gauge L).mkQ
  exact funext fun k => S.still (Shift.panel 1 x k)

theorem faithful : Function.Injective (realize S) := by
  intro x y h
  rw [readout,readout,eq_mk,relation] at h
  obtain ⟨f,g,z,eq⟩ := h
  refine Shift.affine_unique 1 one_ne_zero x y (S.av f) (S.av g) ?_
  intro k
  have hv := congrArg S.av (eq k)
  change S.av (S.put (Shift.panel 1 x k) - S.put (Shift.panel 1 y k)) =
    S.av (f + k • g - z k • v (L k)) at hv
  simpa only [map_sub,map_add,map_smul,S.recover,S.kills,smul_zero,sub_zero] using hv

private theorem four (x : Space L) : (4:F)⁻¹ • (x+x+x+x) = x := by
  have e : (4:F) • x = x+x+x+x := by
    rw [show (4:F)=1+1+1+1 by decide,add_smul,add_smul,add_smul,one_smul]
  rw [← e,← mul_smul,inv_mul_cancel₀ (by decide : (4:F) ≠ 0),one_smul]

theorem saturate (d : F → W) (h : (Gauge L).mkQ d ∈ Stationary S) :
    (Gauge L).mkQ (remit S (fun k => S.av (d k))) = (Gauge L).mkQ d := by
  let op := actRows S
  have full : remit S (fun k => S.av (d k)) =
      (4:F)⁻¹ • (d + op d + op (op d) + op (op (op d))) :=
    funext fun k => S.mean (d k)
  have hx : actor S ((Gauge L).mkQ d) = (Gauge L).mkQ d := h
  have step (y : F → W) (e : (Gauge L).mkQ y = (Gauge L).mkQ d) :
      (Gauge L).mkQ (op y) = (Gauge L).mkQ d := by
    change (Gauge L).mkQ (actRows S y) = _
    rw [← descend_mk L (actRows S) (allowed S),e]
    exact hx
  have h₁ := step d rfl
  have h₂ := step _ h₁
  have h₃ := step _ h₂
  rw [full,map_smul,map_add,map_add,map_add,h₁,h₂,h₃]
  exact four _

/-- Triples of invariant row vectors parametrize the phase classes fixed by the operator. -/
@[expose]
def comparison : (A × A × A) ≃ₗ[F] ↥(Stationary S) := by
  let f := LinearMap.codRestrict (Stationary S) (realize S) (included S)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact faithful S (congrArg Subtype.val h)
  · intro y
    obtain ⟨d,h⟩ := (Gauge L).mkQ_surjective y.val
    have hy : (Gauge L).mkQ d ∈ Stationary S := by rw [h]; exact y.property
    let a := fun k => S.av (d k)
    obtain ⟨x,b,c,e⟩ := Shift.affine_fit 1 one_ne_zero a
    refine ⟨x,?_⟩
    apply Subtype.ext
    change realize S x = y.val
    calc
      _ = (Gauge L).mkQ (remit S a) := by
        symm
        rw [readout,eq_mk,relation]
        refine ⟨S.put b,S.put c,fun _ => 0,?_⟩
        intro k
        change S.put (a k) - S.put (Shift.panel 1 x k) =
          S.put b + k • S.put c - (0:F) • v (L k)
        rw [← map_sub,e k,map_add,map_smul,zero_smul,sub_zero]
      _ = _ := (saturate S d hy).trans h

end Order25.RowIncidence.Geometry.TameRow
