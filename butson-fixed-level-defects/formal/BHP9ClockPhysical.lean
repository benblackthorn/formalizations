module

public import BHP9ClockGauge
public import BHP9ClockBounds
public import BHT1LetterRanks
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import BHC5RawUnitBalance
import BHC5LiteralClock

public section

/- Fixed q, one equal Fourier factor inside each of the r ordered slots.
   The two remaining aggregate identities concern complex fixed spaces;
   scalar descent and both gauge cuts are applied here, not presumed. -/
noncomputable section
namespace BHP9.Clock
open Butson.SheetMeasure
open Butson.TensorScale.Literal.Bridge (both holding letters)
open Physical (Balanced)

variable {q : ℕ} [NeZero q] {η : ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Tensor the seed with the order-`q` Fourier matrix before taking powers. -/
@[expose] def inflate (q : ℕ) (H : Matrix I I ℂ) (η : ℂ) :
    Matrix (I × ZMod q) (I × ZMod q) ℂ :=
  Matrix.of fun i j => H i.1 j.1 * η ^ (i.2 * j.2).val

/-- Seed eigenphase cancelling the Fourier gain of residue `t` under twist `u`. -/
@[expose] def cancel (η : ℂ) (t : ZMod q) (u : (ZMod q)ˣ) : ℂ :=
  η ^ ((-t) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)).val

omit [NeZero q] in
private theorem powered (hz : IsPrimitiveRoot η q) (d : ℕ) : (η ^ d) ^ q = 1 := by
  rw [← pow_mul, Nat.mul_comm d q, pow_mul, hz.pow_eq_one, one_pow]

omit [NeZero q] in
theorem cancel_pow (hz : IsPrimitiveRoot η q) (t : ZMod q) (u : (ZMod q)ˣ) :
    cancel η t u ^ q = 1 := powered hz _

theorem inflated_gram {H : Matrix I I ℂ} (hz : IsPrimitiveRoot η q) (hb : Balanced H) :
    Balanced (inflate q H η) := by
  have clock := Physical.raw_balanced hz (1 : (ZMod q)ˣ)
  rw [Partial.raw_one hz] at clock
  exact Physical.balanced_pair hb clock

omit [NeZero q] [Fintype I] [DecidableEq I] in
private theorem inflated_roots {H : Matrix I I ℂ} (hz : IsPrimitiveRoot η q)
    (ht : ∀ i j, H i j ^ q = 1) : ∀ i j, inflate q H η i j ^ q = 1 := by
  intro i j
  change (H i.1 j.1 * η ^ (i.2 * j.2).val) ^ q = 1
  rw [mul_pow, ht, powered hz, one_mul]

/-- Retain only the identity twist and index it by a singleton. -/
@[expose] def alone {X : Type} (B : (ZMod q)ˣ → X) : Unit → X :=
  Function.const Unit (B 1)

omit [NeZero q] in
private theorem one_space (B : (ZMod q)ˣ → Matrix I I ℂ) (r : ℕ) :
    holding B {1} r = sector (alone B) 1 r := by
  apply Submodule.ext
  intro v
  constructor
  · intro h u
    rw [Pi.one_apply, one_smul]
    exact h 1 (Set.mem_singleton _)
  · intro h u hu
    have e : u = 1 := Set.mem_singleton_iff.mp hu
    subst u
    have y := h ()
    rw [Pi.one_apply, one_smul] at y
    exact y

omit [NeZero q] in
private theorem all_space (B : (ZMod q)ˣ → Matrix I I ℂ) (r : ℕ) :
    holding B Set.univ r = sector B 1 r := by
  apply Submodule.ext
  intro v
  constructor
  · intro h u
    rw [Pi.one_apply, one_smul]
    exact h u (Set.mem_univ _)
  · intro h u _
    have y := h u
    rw [Pi.one_apply, one_smul] at y
    exact y

variable [Nonempty I]

theorem ordered_fields {H : Matrix I I ℂ} (hz : IsPrimitiveRoot η q)
    (ht : ∀ i j, H i j ^ q = 1) (hb : Balanced H) (r : ℕ) :
    realDim H r = mult (alone (letters q H)) 1 r ∧
      jointDim H r = mult (letters q H) 1 r := by
  have d := (both hz ht hb r).1
  constructor
  · unfold realDim mult
    rw [d.1, one_space]
  · unfold jointDim mult
    rw [d.2, all_space]

/-- Mode decompositions of the two inflated fixed-space dimensions at every tensor power. -/
structure Aggregate (q : ℕ) [NeZero q] (H : Matrix I I ℂ) (η : ℂ) : Prop where
  /-- The identity-twist dimension is the sum of its cancelling seed multiplicities. -/
  one (r : ℕ) :
    mult (alone (letters q (inflate q H η))) 1 r =
      repeated (alone (letters q H)) (fun t : ZMod q => alone (cancel η t)) r
  /-- The common fixed dimension is the sum of the simultaneous cancelling multiplicities. -/
  joint (r : ℕ) :
    mult (letters q (inflate q H η)) 1 r =
      repeated (letters q H) (cancel η) r

private theorem floor_real {H : Matrix I I ℂ} (hz : IsPrimitiveRoot η q)
    (ht : ∀ i j, H i j ^ q = 1) (hb : Balanced H) (h : Aggregate q H η) (r : ℕ) :
    (q^r)^2 * realDim H r ≤ q * realDim (inflate q H η) r := by
  have d := ordered_fields hz (inflated_roots hz ht) (inflated_gram hz hb) r
  rw [d.1, h.one r, (ordered_fields hz ht hb r).1]
  have e : alone (cancel η (0 : ZMod q)) = 1 := by
    funext u
    simp [alone, cancel]
  have m := neutral r (fun t : ZMod q => mult (alone (letters q H)) (alone (cancel η t)) r)
  rw [e] at m
  exact m

omit [Nonempty I] in
theorem bare_bound {H : Matrix I I ℂ} (hb : Balanced H) (a : ∀ r, Fin r → I)
    (lo : Lower (realDim H)) (hi : Upper (jointDim H)) : Bound H a := by
  apply anchored_bound hb
  refine relative (q := 1) lo ?_ ?_
  · intro r
    simp
  · simpa only [one_pow, Nat.cast_one, mul_one, Upper] using hi

theorem fixed {H : Matrix I I ℂ} (six : Fintype.card I = 6)
    (hb : Balanced H) (roots : ∀ i j, H i j ^ 12 = 1)
    (divides : 12 ∣ q) (hz : IsPrimitiveRoot η q) (h : Aggregate q H η)
    (lo : Lower (realDim H)) (hi : Upper (jointDim H))
    (a : ∀ r, Fin r → I) (b : ∀ r, Fin r → I × ZMod q) :
    (∀ r : ℕ, Fintype.card (Fin r → I × ZMod q) = (6*q)^r) ∧
      Bound H a ∧ Bound (inflate q H η) b := by
  have ht : ∀ i j, H i j ^ q = 1 := by
    intro i j
    obtain ⟨d,hd⟩ := divides
    rw [hd, pow_mul, roots, one_pow]
  have p := inflated_gram hz hb
  refine ⟨?_, bare_bound hb a lo hi, anchored_bound p b ?_⟩
  · intro r
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, six, ZMod.card]
  · have bare : jointDim H = mult (letters q H) 1 :=
      funext fun r => (ordered_fields hz ht hb r).2
    have lifted : jointDim (inflate q H η) = repeated (letters q H) (cancel η) :=
      funext fun r => (ordered_fields hz (inflated_roots hz ht) p r).2.trans (h.joint r)
    rw [bare] at hi
    have up := repeated_upper (letters q H) (cancel η) (cancel_pow hz) hi
    rw [← lifted] at up
    exact relative lo (floor_real hz ht hb h) up

end BHP9.Clock
end
