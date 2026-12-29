module

public import BHP12TraceFrame
public import BHT1LetterRanks

import BHP12TraceRestriction
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

/- Average over distinct maps, not over lists. Stability suffices for
   the sum to land in the simultaneous fixed space. Generation is used
   in the opposite direction, on the very same vector. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.PowerTrace
open Butson.SheetMeasure.Moments (tensor)
open Butson.TensorScale.Literal.Bridge (holding)

private theorem translated {V : Type} [AddCommMonoid V]
    (S : Set (Slot → Slot)) [Fintype S] (a : Equiv.Perm Slot)
    (closed : ∀ f ∈ S, a ∘ f ∈ S) (q : (Slot → Slot) → V) :
    (∑ p : S, q (a ∘ p.val)) = ∑ p : S, q p.val := by
  let b (p : S) : S := ⟨a ∘ p.val, closed _ p.property⟩
  have inj : Function.Injective b := by
    intro x y h
    apply Subtype.ext
    funext i
    exact a.injective (congrFun (congrArg Subtype.val h) i)
  have bij : Function.Bijective b := ⟨inj, Finite.surjective_of_injective inj⟩
  exact bij.sum_comp (fun p => q p.val)

variable {J : Type} [Fintype J] [DecidableEq J]

theorem burnside (E : Matrix J Slot ℂ) (L : Matrix Slot J ℂ)
    (el : E * L = 1) (leq : L * E = 1)
    (B : (ZMod 5)ˣ → Matrix J J ℂ) (π : (ZMod 5)ˣ → Equiv.Perm Slot)
    (read : ∀ u, B u = E * move (π u) * L)
    (U : Set (ZMod 5)ˣ) (S : Set (Slot → Slot)) (hi : id ∈ S)
    (closed : ∀ u ∈ U, ∀ f ∈ S, π u ∘ f ∈ S)
    (generate : ∀ P : (Slot → Slot) → Prop, P id →
      (∀ u ∈ U, ∀ f, P f → P (π u ∘ f)) → ∀ f ∈ S, P f) :
    Traces S (fun r => Module.finrank ℂ (holding B U r)) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Nonempty S := ⟨⟨id, hi⟩⟩
  intro r
  let A := fun p : S => realized E L r p.val
  have lands (v : (Fin r → J) → ℂ) : (∑ p, A p) v ∈ holding B U r := by
    intro u hu
    change Matrix.toLin' (tensor r (B u)) ((∑ p, A p) v) = (∑ p, A p) v
    rw [read u, eval_sum, map_sum]
    calc
      _ = ∑ p : S, realized E L r (π u ∘ p.val) v := by
        exact Finset.sum_congr rfl (fun p _ => realized_mul E L leq r (π u) p.val v)
      _ = _ := translated S (π u) (closed u hu) (fun f => realized E L r f v)
  have fixes (v : holding B U r) (p : S) : A p v.val = v.val := by
    refine generate (fun f => realized E L r f v.val = v.val)
      (realized_id E L el r v.val) ?_ p.val p.property
    intro u hu f ih
    rw [← realized_mul E L leq, ih]
    have h : Matrix.toLin' (tensor r (B u)) v.val = v.val := v.property u hu
    rw [read u] at h
    exact h
  have t := trace_restrict (holding B U r) A lands fixes
  simp only [A, realized_trace E L leq] at t
  rw [Nat.card_eq_fintype_card]
  have pos : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (eq_div_iff pos).mpr
  rw [mul_comm]
  apply Complex.ofReal_injective
  change Complex.ofRealHom ((Fintype.card S : ℝ) *
      (Module.finrank ℂ (holding B U r) : ℝ)) =
    Complex.ofRealHom (∑ p : S, (hits p.val : ℝ)^r)
  rw [map_mul, map_sum]
  simp only [map_pow, map_natCast]
  exact t.symm

end Butson.DirectionLaw.Exceptional.PowerTrace
