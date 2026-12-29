module

public import BHP3FullMarks
public import Mathlib.Data.Fintype.Sum

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- A single synthesis map for the whole 100-dimensional space. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed Paired

/-- Disjoint labels of the gauge and the centered coordinates. -/
abbrev Seat := Marker ⊕ Key
/-- Coordinates on the whole phase space in the gauge and centered basis. -/
abbrev Screen := Seat → ℂ

/-- Project the coordinates onto the gauge summand. -/
@[expose] def high (f : Screen) : Gauge := fun i => f (.inl i)
/-- Project the coordinates onto the centered summand. -/
@[expose] def low (f : Screen) : Vec := fun i => f (.inr i)
/-- Concatenate the row and column phase parameters with the centered coordinates. -/
@[expose] def splitAt (d : Gauge) (x : Vec) : Screen := Sum.elim d x

theorem equal_parts {x y : Screen} (hd : high x = high y) (hl : low x = low y) :
    x = y := by
  funext i
  rcases i with (m|k)
  · exact congrFun hd m
  · exact congrFun hl k

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Add the gauge array to the Fourier expansion of the centered part. -/
noncomputable def synth : Screen →ₗ[ℂ] Tape ℂ where
  toFun f := veil (high f) + (aligned ζ hζ (low f)).val
  map_add' f g := by
    change veil (high f + high g) + (aligned ζ hζ (low f + low g)).val =
      (veil (high f) + (aligned ζ hζ (low f)).val) +
      (veil (high g) + (aligned ζ hζ (low g)).val)
    rw [map_add,map_add]
    change (veil (high f) + veil (high g)) +
      ((aligned ζ hζ (low f)).val + (aligned ζ hζ (low g)).val) = _
    ac_rfl
  map_smul' c f := by
    change veil (c • high f) + (aligned ζ hζ (c • low f)).val =
      c • (veil (high f) + (aligned ζ hζ (low f)).val)
    rw [map_smul,map_smul,smul_add]; rfl

private theorem synth_zero (f : Screen) (hf : synth ζ hζ f = 0) : f = 0 := by
  let y := aligned ζ hζ (low f)
  change veil (high f) + y.val = 0 at hf
  have hmem : veil (high f) ∈ centered := by
    have he : veil (high f) = -y.val := by
      calc
        _ = veil (high f) + y.val + -y.val := by rw [add_assoc,add_neg_cancel,add_zero]
        _ = _ := by rw [hf,zero_add]
    rw [he]
    exact centered.neg_mem y.property
  have hg := veil_zero ((mem_centered _).mp hmem)
  rw [hg,map_zero,zero_add] at hf
  have hl : low f = 0 := (aligned ζ hζ).injective
    ((show y = 0 from Subtype.ext hf).trans (map_zero (aligned ζ hζ)).symm)
  exact equal_parts hg hl

/-- Identify all phase arrays with the direct sum of gauge and centered coordinates. -/
noncomputable def fullFrame : Screen ≃ₗ[ℂ] Tape ℂ := by
  have hi : Function.Injective (synth ζ hζ) := by
    intro x y e
    exact sub_eq_zero.mp (synth_zero ζ hζ (x-y) (by rw [map_sub,e,sub_self]))
  have hm : Module.finrank ℂ Screen = Module.finrank ℂ (Tape ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum,marker_card,key_card]; decide
  exact reciprocal (synth ζ hζ) hi
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hm).mp hi)

theorem fullFrame_apply (f : Screen) :
    fullFrame ζ hζ f = veil (high f) + (aligned ζ hζ (low f)).val := by rfl

end BHP3Rect.Full
