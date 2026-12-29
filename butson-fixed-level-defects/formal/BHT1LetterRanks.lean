module

public import BHT1LiteralGram
public import BHT1RowIntertwiner

import BHC5RealRows

public section

/- Full physical row dimensions. The right sides are complex finranks
   of simultaneous eigenspaces on one word vector; no closure or gauge. -/
namespace Butson.TensorScale.Literal.Bridge

open Butson.SheetMeasure
open BHP3Rect.Numbered (rows)
open Physical (Balanced)
open Moments (tensor)
open Cyclo (twist stack real_dimension rational_dimension)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Berezin matrices of the simultaneous Galois twists of the seed. -/
@[expose] noncomputable def letters (q : ℕ) (H : Matrix I I ℂ)
    (u : (ZMod q)ˣ) : Matrix (I × I) (I × I) ℂ :=
  rectangle (twist H u)

variable {q : ℕ} [NeZero q]

/-- Common fixed vectors of the selected tensor actions. -/
@[expose] noncomputable def holding (B : (ZMod q)ˣ → Matrix J J ℂ) (S : Set (ZMod q)ˣ)
    (r : ℕ) : Submodule ℂ ((Fin r → J) → ℂ) where
  carrier := {v | ∀ u ∈ S, Matrix.toLin' (tensor r (B u)) v = v}
  zero_mem' := by
    intro u _
    exact map_zero _
  add_mem' := by
    intro x y hx hy u hu
    rw [map_add, hx u hu, hy u hu]
  smul_mem' := by
    intro c x hx u hu
    rw [map_smul, hx u hu]

omit [NeZero q] in
theorem mem_holding (B : (ZMod q)ˣ → Matrix J J ℂ) (S : Set (ZMod q)ˣ)
    (r : ℕ) (v : (Fin r → J) → ℂ) :
    v ∈ holding B S r ↔ ∀ u ∈ S, (tensor r (B u)).mulVec v = v := Iff.rfl

/-- Identify both phase dimensions with the corresponding fixed-space dimensions. -/
@[expose] def Dimensions (H : Matrix I I ℂ) (B : (ZMod q)ˣ → Matrix J J ℂ) (r : ℕ) : Prop :=
  Module.finrank ℝ (rows Complex.ofRealHom (tensor r H)) =
    Module.finrank ℂ (holding B {1} r) ∧
  Module.finrank ℚ (rows (Rat.castHom ℂ) (tensor r H)) =
    Module.finrank ℂ (holding B Set.univ r)

variable [Nonempty I] {ξ : ℂ} {H : Matrix I I ℂ}

theorem direct (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1)
    (h : Balanced H) (e : I × I ≃ J) (B : (ZMod q)ˣ → Matrix J J ℂ) (r : ℕ)
    (read : ∀ u x y, rectangle (twist H u) x y = B u (e x) (e y)) :
    Dimensions H B r := by
  have hb := all_balanced hz ht h
  constructor
  · let U := rows (RingHom.id ℂ) (tensor r H)
    have eq (Y : Matrix (Fin r → I) (Fin r → I) ℂ) :
        Y ∈ U ↔ pack e r Y ∈ holding B {1} r := by
      have one := row_letter e r (read 1) (hb 1) Y
      rw [one_twist (tower_roots ht r)] at one
      rw [mem_holding]
      constructor
      · intro y u hu
        have he : u = 1 := Set.mem_singleton_iff.mp hu
        rw [he]
        exact one.mp y
      · intro y
        exact one.mpr (y 1 (Set.mem_singleton _))
    exact (real_dimension (tensor r H)).trans
      (transfer e r U (holding B {1} r) eq).finrank_eq
  · have eq (Y : Matrix (Fin r → I) (Fin r → I) ℂ) :
        Y ∈ stack q (tensor r H) ↔ pack e r Y ∈ holding B Set.univ r := by
      rw [mem_holding]
      change (∀ u : (ZMod q)ˣ, Y ∈ rows (RingHom.id ℂ) (twist (tensor r H) u)) ↔ _
      exact ⟨fun y u _ => (row_letter e r (read u) (hb u) Y).mp (y u),
        fun y u => (row_letter e r (read u) (hb u) Y).mpr (y u (Set.mem_univ _))⟩
    exact (rational_dimension hz (tensor r H) (tower_roots ht r)).trans
      (transfer e r (stack q (tensor r H)) (holding B Set.univ r) eq).finrank_eq

theorem both (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1)
    (h : Balanced H) (r : ℕ) :
    Dimensions H (letters q H) r ∧
    Dimensions (pair H) (fun u => pair (letters q H u)) r := by
  constructor
  · exact direct hz ht h (Equiv.refl (I × I)) (letters q H) r (fun _ _ _ => rfl)
  · refine direct hz (pair_roots ht) (pair_balanced h) (regroup I)
      (fun u => pair (letters q H u)) r ?_
    intro u x y
    rw [twist_pair]
    exact pair_rectangle (twist H u) x y

end Butson.TensorScale.Literal.Bridge
