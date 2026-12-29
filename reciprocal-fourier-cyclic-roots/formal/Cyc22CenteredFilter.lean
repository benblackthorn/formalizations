module

public import Cyc22CenteredSpin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Parity, multiplicities, centering and positivity on the original ordered filter. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement renaming c22OrbitSite_ext → crt_ext

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

/-- Parity slice and occupied residue set, retaining the original shore labels. -/
@[expose] def slice (U : Shore) (b : ZMod 2) : Shore :=
  U.filter fun i => c22OrbitParity i = b

/-- Residues present in the translated mask. -/
@[expose] def occupied (U : Shore) : Finset (ZMod 11) := U.image c22OrbitResidue

theorem mem_slice (U : Shore) (b : ZMod 2) (i : Fin 22) :
    i ∈ slice U b ↔ i ∈ U ∧ c22OrbitParity i = b :=
  Finset.mem_filter

theorem mem_occupied (U : Shore) (x : ZMod 11) :
    x ∈ occupied U ↔ ∃ i ∈ U, c22OrbitResidue i = x :=
  Finset.mem_image

theorem even_zero (i : Fin 22) : c22OrbitParity i = 0 ↔ i.val % 2 = 0 := by
  constructor
  · intro h
    exact (read_bit i).symm.trans (congrArg (fun z : ZMod 2 => z.val) h)
  · intro h
    apply val_injective
    exact (read_bit i).trans h

private theorem evens (U : Shore) : slice U 0 = U.filter fun i => i.val % 2 = 0 := by
  apply Finset.ext
  intro i
  rw [mem_slice, Finset.mem_filter, even_zero]

private theorem odds (U : Shore) : slice U 1 = U.filter fun i => ¬ i.val % 2 = 0 := by
  apply Finset.ext
  intro i
  rw [mem_slice, Finset.mem_filter, ← even_zero]
  rcases bit_cases (c22OrbitParity i) with h | h <;> simp [h]

theorem slice_total (U : Shore) : (slice U 0).card + (slice U 1).card = U.card := by
  rw [evens, odds]
  exact Finset.card_filter_add_card_filter_not _

theorem slice_majority (U : Shore) :
    max (slice U 0).card (slice U 1).card = majority U := by
  unfold majority
  rw [evens, odds]

theorem slice_occupied (U : Shore) (b : ZMod 2) :
    (occupied (slice U b)).card = (slice U b).card := by
  unfold occupied
  apply Finset.card_image_iff.mpr
  intro x hx y hy hr
  exact crt_ext hr (((mem_slice _ _ _).mp hx).2.trans ((mem_slice _ _ _).mp hy).2.symm)

theorem occupied_card (U : Shore) : (occupied U).card = (U.image residue).card := by
  have he : (occupied U).image (fun r => r.val) = U.image residue := by
    apply Finset.ext
    intro k
    simp only [occupied, Finset.mem_image]
    constructor
    · rintro ⟨r, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (read_residue i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨c22OrbitResidue i, ⟨i, hi, rfl⟩, read_residue i⟩
  rw [← he]
  exact (Finset.card_image_of_injective (occupied U) val_injective).symm

theorem turn_slice (s : Spin) (U : Shore) (b : ZMod 2) :
    slice (turn s U) (b + s.2) = turn s (slice U b) := by
  apply Finset.ext
  intro j
  simp only [mem_slice, mem_turn]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hb⟩
    rw [spinSite_bit] at hb
    exact ⟨i, ⟨hi, add_right_cancel hb⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, by rw [spinSite_bit, hb]⟩

theorem turn_majority (s : Spin) (U : Shore) :
    majority (turn s U) = majority U := by
  have h (b : ZMod 2) : (slice (turn s U) (b + s.2)).card = (slice U b).card := by
    rw [turn_slice, turn_card]
  have h₀ := h 0
  have h₁ := h 1
  rw [← slice_majority, ← slice_majority U]
  rcases bit_cases s.2 with hs | hs
  · rw [hs, add_zero] at h₀ h₁
    rw [h₀, h₁]
  · rw [hs, zero_add] at h₀
    rw [hs, show (1 : ZMod 2) + 1 = 0 by decide] at h₁
    rw [h₀, h₁, max_comm]

theorem turn_occupied (s : Spin) (U : Shore) :
    occupied (turn s U) = (occupied U).image (fun x => slope s.1 * x) := by
  apply Finset.ext
  intro x
  simp only [mem_occupied, mem_turn, Finset.mem_image]
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨c22OrbitResidue j, ⟨j, hj, rfl⟩, (spinSite_residue s j).symm⟩
  · rintro ⟨r, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨spinSite s j, ⟨j, hj, rfl⟩, spinSite_residue s j⟩

theorem turn_doubles (s : Spin) (U : Shore) :
    doubles (turn s U) = doubles U := by
  have inj : Function.Injective (fun x : ZMod 11 => slope s.1 * x) :=
    fun _ _ h => mul_left_cancel₀ (slope_ne _) h
  unfold doubles
  rw [turn_card, ← occupied_card, ← occupied_card U, turn_occupied,
    Finset.card_image_of_injective _ inj]

/-- Mass is an ordinary sum before projection; do not sum over occupied residues. -/
theorem turn_zero_mass (s : Spin) {U : Shore} (h : mass U % 11 = 0) :
    mass (turn s U) % 11 = 0 := by
  have castMass (V : Shore) : (mass V : ZMod 11) = ∑ i ∈ V, c22OrbitResidue i := by
    simp only [mass, Nat.cast_sum, c22OrbitResidue]
  have he : (mass (turn s U) : ZMod 11) = slope s.1 * (mass U : ZMod 11) := by
    rw [castMass, castMass U, turn, c22OrbitMove, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact spinSite_residue s i
  have hz : (mass U : ZMod 11) = 0 := by
    apply val_injective
    change (mass U : ZMod 11).val = 0
    rw [ZMod.val_natCast, h]
  rw [hz, mul_zero] at he
  have hv := congrArg (fun z : ZMod 11 => z.val) he
  rw [ZMod.val_natCast] at hv
  exact hv

/-- Pair of independently chosen rotations. -/
abbrev Spins := Spin × Spin

/-- Apply the two rotations to the corresponding masks. -/
@[expose] noncomputable def act (g : Spins) (p : Masks) : Masks := (turn g.1 p.1, turn g.2 p.2)

theorem act_zero (p : Masks) : act 0 p = p := by
  apply Prod.ext
  · exact turn_zero p.1
  · exact turn_zero p.2

theorem act_add (g h : Spins) (p : Masks) : act (g + h) p = act g (act h p) := by
  apply Prod.ext
  · exact turn_add g.1 h.1 p.1
  · exact turn_add g.2 h.2 p.2

theorem act_loss (q : C22ProjectiveRoot) (g : Spins) (p : Masks) :
    loss q (sites (act g p)) = loss q (sites p) := by
  have hr : (c22OrderedFourierMinor q (turn g.1 p.1) (turn g.2 p.2)).rank =
        (c22OrderedFourierMinor q p.1 p.2).rank :=
    c22OrderedFourierMinor_rank_move q (spinMotion g.1.1) (spinMotion g.2.1)
      g.1.2 g.2.2 p.1 p.2
  simp only [loss_sites, act, turn_card, hr]

theorem act_oneSites (q : C22ProjectiveRoot) (g : Spins) {p : Masks} (hp : p ∈ oneSites q) :
    act g p ∈ oneSites q := by
  obtain ⟨hs, hf, hl, hm, hd⟩ := (mem_oneSites q p).mp hp
  refine (mem_oneSites q _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mem_shape, act, turn_card] using hs
  · simpa only [Fits, act, turn_majority, turn_doubles, turn_card] using hf
  · rw [act_loss]
    exact hl
  · exact (turn_majority g.1 p.1).trans hm
  · exact (turn_doubles g.2 p.2).trans hd

theorem act_centered (q : C22ProjectiveRoot) (g : Spins) {p : Masks}
    (hp : p ∈ centered q) : act g p ∈ centered q := by
  rw [centered, Finset.mem_filter, centered_coordinates] at hp ⊢
  exact ⟨act_oneSites q g hp.1, turn_zero_mass g.1 hp.2.1, turn_zero_mass g.2 hp.2.2⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
