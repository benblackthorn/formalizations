module

public import Order25WalkCodec
public import Order25ActorKeys
import Mathlib.Algebra.Field.ZMod

/-! Parametrize fixed assignments by the orbits of the dilation. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Walk
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct
open scoped Classical

/-- With fibres fixed, three binomial terms represent functions modulo affine differences. -/
def three : Model still (F × F × F) where
  readout x := Shift.panel 1 x
  stays x k := by rw [idle_key]
  detects x y := by
    rintro ⟨a,b,h⟩
    exact Shift.affine_unique 1 one_ne_zero x y a b h
  covers f _ := by
    obtain ⟨x,a,b,h⟩ := Shift.affine_fit 1 one_ne_zero f
    exact ⟨x,a,b,h⟩

theorem stopped : score (step,still) = 125 := by
  rw [cost still tame_still three,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_prod,ZMod.card]

variable {ι : Type} (T : Cycles.Chart ι) (e : F)

/-- Functions on the dilation orbits with value zero on the orbit of the center. -/
abbrev Positions := {x : ι → F // x (T.slot 0) = 0}

/-- Split off the value on the central orbit and subtract it from every orbit value. -/
def splitPosition : (ι → F) ≃ (F × Positions T) where
  toFun f := (f (T.slot 0),⟨fun j => f j - f (T.slot 0),sub_self _⟩)
  invFun p := fun j => p.2.val j + p.1
  left_inv f := funext fun j => sub_add_cancel (f j) (f (T.slot 0))
  right_inv p := by
    apply Prod.ext
    · change p.2.val (T.slot 0) + p.1 = p.1
      rw [p.2.property,zero_add]
    · apply Subtype.ext
      funext j
      change p.2.val j+p.1-(p.2.val (T.slot 0)+p.1) = p.2.val j
      rw [p.2.property,zero_add,add_sub_cancel_right]

theorem total [Fintype ι] :
    5 * Nat.card (Positions T) = 5 ^ Fintype.card ι := by
  have h := (Fintype.card_congr (splitPosition T)).symm
  rw [Fintype.card_prod,Fintype.card_fun,ZMod.card] at h
  rw [Nat.card_eq_fintype_card]
  exact h

theorem orbit_key (k : F) :
    key (dilation T e) k = Cycles.step T (Cycles.centre T e) k :=
  clock_dilate T e k

theorem tame_key : Tame (dilation T e) := by
  intro k
  simp only [orbit_key]
  exact Cycles.period _ _ _

theorem not_one : T.q - 1 ≠ 0 :=
  (by decide : ∀ q : F, q=4 ∨ q=2 ∨ q=3 → q-1 ≠ 0) T.q T.slope

private theorem no_linear (x y : Positions T)
    (h : Related (Cycles.expand T (Cycles.centre T e) x.val)
      (Cycles.expand T (Cycles.centre T e) y.val)) : x = y := by
  let c := Cycles.centre T e
  obtain ⟨u,v,eq⟩ := h
  have slope (k : F) : u + Cycles.step T c k * v = u + k*v := by
    rw [← eq (Cycles.step T c k),← eq k]
    simp only [c,Cycles.expand_step]
  have z : (T.q-1)*v = 0 := by
    calc
      _ = (u + Cycles.step T c (c+1) * v) - (u + (c+1)*v) := by unfold Cycles.step; ring
      _ = 0 := sub_eq_zero.mpr (slope (c+1))
  have hv : v = 0 := (mul_eq_zero.mp z).resolve_left (not_one T)
  have flat (j : ι) : x.val j - y.val j = u := by
    have t := eq (Cycles.atKey T c j)
    simpa only [c,Cycles.expand,Cycles.index_repr,hv,mul_zero,add_zero] using t
  have hu := flat (T.slot 0)
  rw [x.property,y.property,sub_zero] at hu
  exact Subtype.ext (funext fun j => sub_eq_zero.mp ((flat j).trans hu.symm))

private theorem span_orbits (f : F → F)
    (h : Related (fun k => f (key (dilation T e) k)) f) :
    ∃ x : Positions T, Related f (Cycles.expand T (Cycles.centre T e) x.val) := by
  let c := Cycles.centre T e
  obtain ⟨u,v,hv⟩ := h
  have eq (k : F) : f (Cycles.step T c k) - f k = u+k*v := by
    rw [← orbit_key T e k]
    exact hv k
  have hc := eq c
  rw [Cycles.fixed_key,sub_self] at hc
  let b := (T.q-1)⁻¹ * v
  have hb : (T.q-1)*b = v := by
    unfold b
    rw [← mul_assoc,mul_inv_cancel₀ (not_one T),one_mul]
  let g := fun k => f k - k*b
  have same (k : F) : g (Cycles.step T c k) = g k := by
    unfold g
    have diff : (Cycles.step T c k-k)*b = (k-c)*v := by
      calc
        _ = (k-c)*((T.q-1)*b) := by unfold Cycles.step; ring
        _ = _ := by rw [hb]
    apply sub_eq_zero.mp
    calc
      _ = (f (Cycles.step T c k)-f k) - (Cycles.step T c k-k)*b := by ring
      _ = u+c*v := by rw [eq k,diff]; ring
      _ = 0 := hc.symm
  let y := fun j => g (Cycles.atKey T c j)
  let a := y (T.slot 0)
  let x : Positions T := ⟨fun j => y j - a,sub_self _⟩
  refine ⟨x,a,b,fun k => ?_⟩
  have t : Cycles.expand T c y k = g k := congrFun (Cycles.recover T c g same) k
  change f k - (Cycles.expand T c y k - a) = a+k*b
  rw [t]
  unfold g
  ring

/-- For a dilation, represent fixed classes by values on the cycles normalized at the center. -/
def byOrbits : Model (dilation T e) (Positions T) where
  readout x := Cycles.expand T (Cycles.centre T e) x.val
  stays x k := by rw [orbit_key,Cycles.expand_step]
  detects := no_linear T e
  covers := span_orbits T e

theorem divided [Fintype ι] :
    5 * score (step,dilation T e) = 5 ^ Fintype.card ι := by
  rw [cost (dilation T e) (tame_key T e) (byOrbits T e)]
  exact total T

end Order25.RowIncidence.Geometry.Walk
