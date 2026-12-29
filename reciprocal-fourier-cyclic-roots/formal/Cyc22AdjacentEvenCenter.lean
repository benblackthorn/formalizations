module

public import Cyc22PaleyAdjacentInput
public import Cyc22SquareNullity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! A conditional translation quotient of the majority-six, one-double adjacent bin.
The unresolved part is equality of losses on the ordered sites. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

/-- Add an even amount, without reversing either of the two shore coordinates. -/
@[expose] def step (a : ℕ) (i : Fin 22) : Fin 22 :=
  ⟨(i.val + 2 * a) % 22, Nat.mod_lt _ (by decide)⟩

/-- Translate a mask by the indicated step. -/
@[expose] def shift (a : ℕ) (U : Shore) : Shore := U.image (step a)

/-- Apply separate translations to the two masks. -/
@[expose] def move (a b : ℕ) (p : Masks) : Masks :=
  (shift a p.1, shift b p.2)

private theorem step_inj (a : ℕ) : Function.Injective (step a) := by
  intro i j h
  have he := congrArg Fin.val h
  change (i.val + 2 * a) % 22 = (j.val + 2 * a) % 22 at he
  apply Fin.ext
  omega

theorem shift_card (a : ℕ) (U : Shore) : (shift a U).card = U.card :=
  Finset.card_image_of_injective U (step_inj a)

private theorem undo (a b : ℕ) (hab : a + b = 11) (U : Shore) :
    shift b (shift a U) = U := by
  have hinv (i : Fin 22) : step b (step a i) = i := by
    apply Fin.ext
    change ((i.val + 2 * a) % 22 + 2 * b) % 22 = i.val
    omega
  apply Finset.ext
  intro i
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
    rw [hinv]
    exact hk
  · intro hi
    exact ⟨step a i, ⟨i, hi, rfl⟩, hinv i⟩

private theorem preserved_filter (a : ℕ) (U : Shore)
    (P : Fin 22 → Prop) [DecidablePred P] (h : ∀ i, P (step a i) ↔ P i) :
    ((shift a U).filter P).card = (U.filter P).card := by
  have he : (shift a U).filter P = shift a (U.filter P) := by
    apply Finset.ext
    intro i
    simp only [shift, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hp⟩
      exact ⟨j, ⟨hj, (h j).mp hp⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hp⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, (h j).mpr hp⟩
  rw [he, shift_card]

theorem shift_majority (a : ℕ) (U : Shore) :
    majority (shift a U) = majority U := by
  have even (i : Fin 22) : (step a i).val % 2 = 0 ↔ i.val % 2 = 0 := by
    change ((i.val + 2 * a) % 22) % 2 = 0 ↔ i.val % 2 = 0
    omega
  unfold majority
  rw [preserved_filter a U (fun i => i.val % 2 = 0) even,
      preserved_filter a U (fun i => ¬ i.val % 2 = 0) (fun i => not_congr (even i))]

theorem shift_doubles (a : ℕ) (U : Shore) :
    doubles (shift a U) = doubles U := by
  let rot : ℕ → ℕ := fun x => (x + 2 * a) % 11
  have act (i : Fin 22) : residue (step a i) = rot (residue i) := by
    change ((i.val + 2 * a) % 22) % 11 = (i.val % 11 + 2 * a) % 11
    omega
  have im : (shift a U).image residue = (U.image residue).image rot := by
    apply Finset.ext
    intro k
    simp only [shift, Finset.mem_image]
    constructor
    · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨residue j, ⟨j, hj, rfl⟩, (act j).symm⟩
    · rintro ⟨r, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨step a j, ⟨j, hj, rfl⟩, act j⟩
  have inj : Set.InjOn rot ↑(U.image residue) := by
    intro x hx y hy he
    have small : ∀ r ∈ U.image residue, r < 11 := by
      intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ (by decide : 0 < 11)
    have hx' := small x hx
    have hy' := small y hy
    change (x + 2 * a) % 11 = (y + 2 * a) % 11 at he
    omega
  unfold doubles
  rw [shift_card, im, Finset.card_image_iff.mpr inj]

/-- The exact missing physical hypothesis. Both entries of a mask move independently. -/
@[expose] def ShiftLoss (q : C22ProjectiveRoot) : Prop :=
  ∀ p ∈ shape 9 10, ∀ (a b : ℕ),
    loss q (sites (move a b p)) = loss q (sites p)

/-- Sufficient rank input uses the original row and column order, never the transpose. -/
theorem shift_loss_of_rank (q : C22ProjectiveRoot)
    (hr : ∀ U V : Shore, U.card = 9 → V.card = 10 → ∀ a b : ℕ,
      (c22OrderedFourierMinor q (shift a U) (shift b V)).rank =
        (c22OrderedFourierMinor q U V).rank) : ShiftLoss q := by
  intro p hp a b
  obtain ⟨hu, hv⟩ := mem_shape.mp hp
  have h := hr p.1 p.2 hu hv a b
  simp only [loss_sites, move, shift_card, h]

/-- Repeated sites having exactly one doubled column residue. -/
@[expose] noncomputable def oneSites (q : C22ProjectiveRoot) : Finset Masks :=
  (repeated q).filter fun p => doubles p.2 = 1

theorem mem_oneSites (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ oneSites q ↔ p ∈ shape 9 10 ∧ Fits p ∧ 0 < loss q (sites p) ∧
      majority p.1 = 6 ∧ doubles p.2 = 1 := by
  simp only [oneSites, repeated, majorSix, positiveSites, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨⟨hs, hf, hl⟩, hm⟩, _⟩, hd⟩
    exact ⟨hs, hf, hl, hm, hd⟩
  · rintro ⟨hs, hf, hl, hm, hd⟩
    exact ⟨⟨⟨⟨hs, hf, hl⟩, hm⟩, by omega⟩, hd⟩

theorem move_oneSites (q : C22ProjectiveRoot) (h : ShiftLoss q)
    {p : Masks} (hp : p ∈ oneSites q) (a b : ℕ) : move a b p ∈ oneSites q := by
  obtain ⟨hs, hf, hl, hm, hd⟩ := (mem_oneSites q p).mp hp
  refine (mem_oneSites q _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mem_shape, move, shift_card] using hs
  · simpa only [Fits, move, shift_majority, shift_doubles, shift_card] using hf
  · rw [h p hs a b]
    exact hl
  · exact (shift_majority a p.1).trans hm
  · exact (shift_doubles b p.2).trans hd

/-- Centering uses all original labels with multiplicity before reducing modulo 11. -/
@[expose] def mass (U : Shore) : ℕ := ∑ i ∈ U, i.val

theorem shift_mass (a : ℕ) (U : Shore) :
    mass (shift a U) % 11 = (mass U + U.card * (2 * a)) % 11 := by
  unfold mass shift
  rw [Finset.sum_image (step_inj a).injOn]
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_mul, Nat.one_mul]
    have e : (step a i).val % 11 = (i.val + 2 * a) % 11 := by
      change ((i.val + 2 * a) % 22) % 11 = (i.val + 2 * a) % 11
      omega
    omega

/-- 8 inverts 2·9 and 5 inverts 2·10 modulo 11. -/
@[expose] def tag (k : ℕ) (U : Shore) : Fin 11 :=
  ⟨(k * mass U) % 11, Nat.mod_lt _ (by decide)⟩

private theorem tag_shift (k a : ℕ) (U : Shore)
    (hs : k = 8 ∧ U.card = 9 ∨ k = 5 ∧ U.card = 10) :
    (tag k (shift a U)).val = ((tag k U).val + a) % 11 := by
  have h := shift_mass a U
  change (k * mass (shift a U)) % 11 = ((k * mass U) % 11 + a) % 11
  rcases hs with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> rw [hc] at h <;> omega

/-- Pair of position tags used to centre a site. -/
@[expose] def positions (p : Masks) : Fin 11 × Fin 11 := (tag 8 p.1, tag 5 p.2)

/-- Sites with one double and both position tags equal to zero. -/
@[expose] noncomputable def centered (q : C22ProjectiveRoot) : Finset Masks :=
  (oneSites q).filter fun p => positions p = (0, 0)

theorem centered_coordinates (p : Masks) :
    positions p = (0, 0) ↔ mass p.1 % 11 = 0 ∧ mass p.2 % 11 = 0 := by
  constructor
  · intro h
    have hr := congrArg (fun u : Fin 11 × Fin 11 => u.1.val) h
    have hc := congrArg (fun u : Fin 11 × Fin 11 => u.2.val) h
    change (8 * mass p.1) % 11 = 0 at hr
    change (5 * mass p.2) % 11 = 0 at hc
    omega
  · intro h
    apply Prod.ext
    · apply Fin.ext
      change (8 * mass p.1) % 11 = 0
      omega
    · apply Fin.ext
      change (5 * mass p.2) % 11 = 0
      omega

private abbrev subtract (t : Fin 11 × Fin 11) (p : Masks) :=
  move (11 - t.1.val) (11 - t.2.val) p

private abbrev addBack (t : Fin 11 × Fin 11) (p : Masks) :=
  move t.1.val t.2.val p

private theorem subtract_add (t : Fin 11 × Fin 11) (p : Masks) :
    subtract t (addBack t p) = p := by
  apply Prod.ext
  · exact undo t.1.val (11 - t.1.val) (by omega) p.1
  · exact undo t.2.val (11 - t.2.val) (by omega) p.2

private theorem add_subtract (t : Fin 11 × Fin 11) (p : Masks) :
    addBack t (subtract t p) = p := by
  apply Prod.ext
  · exact undo (11 - t.1.val) t.1.val (by omega) p.1
  · exact undo (11 - t.2.val) t.2.val (by omega) p.2

private theorem to_center (q : C22ProjectiveRoot) (h : ShiftLoss q)
    {p : Masks} (hp : p ∈ oneSites q) : subtract (positions p) p ∈ centered q := by
  obtain ⟨hr, hc⟩ := mem_shape.mp ((mem_oneSites q p).mp hp).1
  rw [centered, Finset.mem_filter]
  refine ⟨move_oneSites q h hp (11 - (positions p).1.val) (11 - (positions p).2.val), ?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (tag 8 (shift (11 - (tag 8 p.1).val) p.1)).val = 0
    rw [tag_shift _ _ _ (Or.inl ⟨rfl, hr⟩)]
    omega
  · apply Fin.ext
    change (tag 5 (shift (11 - (tag 5 p.2).val) p.2)).val = 0
    rw [tag_shift _ _ _ (Or.inr ⟨rfl, hc⟩)]
    omega

private theorem recover_position (q : C22ProjectiveRoot)
    (t : Fin 11 × Fin 11) {p : Masks} (hp : p ∈ centered q) :
    positions (addBack t p) = t := by
  rw [centered, Finset.mem_filter] at hp
  obtain ⟨hbin, hz⟩ := hp
  obtain ⟨hr, hc⟩ := mem_shape.mp ((mem_oneSites q p).mp hbin).1
  apply Prod.ext
  · have h₀ : tag 8 p.1 = 0 := congrArg Prod.fst hz
    apply Fin.ext
    change (tag 8 (shift t.1.val p.1)).val = t.1.val
    rw [tag_shift _ _ _ (Or.inl ⟨rfl, hr⟩), h₀]
    change (0 + t.1.val) % 11 = t.1.val
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt t.1.isLt
  · have h₀ : tag 5 p.2 = 0 := congrArg Prod.snd hz
    apply Fin.ext
    change (tag 5 (shift t.2.val p.2)).val = t.2.val
    rw [tag_shift _ _ _ (Or.inr ⟨rfl, hc⟩), h₀]
    change (0 + t.2.val) % 11 = t.2.val
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt t.2.isLt

private noncomputable def siteEquiv (q : C22ProjectiveRoot) (h : ShiftLoss q) :
    ↥(oneSites q) ≃ (Fin 11 × Fin 11) × ↥(centered q) where
  toFun x := (positions x.val, ⟨subtract (positions x.val) x.val, to_center q h x.property⟩)
  invFun y := ⟨addBack y.1 y.2.val, by
    have hy : y.2.val ∈ centered q := y.2.property
    exact move_oneSites q h (Finset.mem_filter.mp hy).1 y.1.1.val y.1.2.val⟩
  left_inv x := Subtype.ext (add_subtract (positions x.val) x.val)
  right_inv y := by
    have ht := recover_position q y.1 y.2.property
    apply Prod.ext
    · exact ht
    · apply Subtype.ext
      change subtract (positions (addBack y.1 y.2.val)) (addBack y.1 y.2.val) = y.2.val
      rw [ht]
      exact subtract_add y.1 y.2.val

theorem one_double_card (q : C22ProjectiveRoot) (h : ShiftLoss q) :
    ((repeated q).filter fun p => doubles p.2 = 1).card = 121 * (centered q).card := by
  have hc := Fintype.card_congr (siteEquiv q h)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hc
  exact hc

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
