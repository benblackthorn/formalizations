module

public import Order25WalkSlice

/-! Identify fixed phase classes with scalar representatives modulo affine differences and
count them from a transversal. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Walk
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct Offsets
open Shift (project section_v)
open Reversal (plain)
open LegendrePairs.Order25.Lines.Orbit (mass)
open scoped Classical

/-- Two scalar functions differ by an affine function of the fibre coordinate. -/
@[expose]
def Related (f g : F → F) : Prop := ∃ u v : F, ∀ k, f k-g k = u+k*v

theorem exact_class (f g : F → F) : encode f = encode g ↔ Related f g := by
  unfold encode
  rw [Shift.class_iff]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a.val.val 2,b.val.val 2,fun k => ?_⟩
    have z := h k
    change project plain (quad (f k)).val - project plain (quad (g k)).val = _ at z
    rw [section_v,section_v] at z
    have e := congrArg (fun w : Shift.V => w.val.val 2) z
    change (quad (f k)).val.val 2 - (quad (g k)).val.val 2 = _ at e
    rw [at_two,at_two] at e
    exact e
  · rintro ⟨a,b,h⟩
    refine ⟨quad a,quad b,fun k => ?_⟩
    change project plain (quad (f k)).val - project plain (quad (g k)).val = _
    rw [section_v,section_v]
    refine (map_sub quad (f k) (g k)).symm.trans ?_
    rw [h k]
    change quad (a+k • b) = _
    rw [map_add,map_smul]

theorem encoded_turn (a : Aff) (f : F → F) :
    turn a (encode f) = encode (fun k => f (key a k)) := by
  unfold encode
  rw [turn_mk,Shift.class_iff]
  refine ⟨0,0,fun k => ?_⟩
  change residual (quad (f (key a k))) - project plain (quad (f (key a k))).val = _
  rw [residual_quad,section_v]
  rw [smul_zero,zero_add]
  exact sub_self (quad (f (key a k)))

theorem encoded_iff (a : Aff) (f : F → F) :
    encode f ∈ held a ↔ Related (fun k => f (key a k)) f := by
  change turn a (encode f) = encode f ↔ _
  rw [encoded_turn,exact_class]

/-- A complete transversal of the scalar fixed classes for a single key actor. -/
structure Model (a : Aff) (A : Type) where
  /-- The invariant scalar function chosen to represent each class modulo affine differences. -/
  readout : A → F → F
  stays : ∀ x k, readout x (key a k) = readout x k
  detects : ∀ x y, Related (readout x) (readout y) → x = y
  covers : ∀ f, Related (fun k => f (key a k)) f → ∃ x, Related f (readout x)

variable {A : Type} (a : Aff) (ha : Tame a) (S : Model a A)

/-- Encode an invariant scalar representative as a fixed class via the quadratic row function. -/
def classOf (x : A) : ↥(held a) :=
  ⟨encode (S.readout x),(encoded_iff a _).mpr ⟨0,0,fun k => by
    simp only [S.stays,sub_self,mul_zero,zero_add]⟩⟩

include ha S

theorem bijective : Function.Bijective (classOf a S) := by
  constructor
  · intro x y h
    have t : encode (S.readout x) = encode (S.readout y) := congrArg Subtype.val h
    exact S.detects x y ((exact_class _ _).mp t)
  · intro z
    obtain ⟨f,hf⟩ := all_rows (row_held a ha z.property)
    have hx : encode f ∈ held a := by rw [hf]; exact z.property
    obtain ⟨x,hx'⟩ := S.covers f ((encoded_iff a f).mp hx)
    exact ⟨x,Subtype.ext (((exact_class _ _).mpr hx').symm.trans hf)⟩

theorem cost : score (step,a) = Nat.card A := by
  let u := Equiv.ofBijective (classOf a S) (bijective a ha S)
  have m : mass (step,a) base = Nat.card A :=
    (fixed_mass a).trans (Nat.card_congr u).symm
  have h := via (step,a) (unique a ha) (fun _ => Nat.card A) (fun _ => m)
  simpa only [Finset.sum_const,Finset.card_univ,
    show Fintype.card Unit = 1 by decide,nsmul_eq_mul,Nat.cast_id,one_mul] using h

end Order25.RowIncidence.Geometry.Walk
