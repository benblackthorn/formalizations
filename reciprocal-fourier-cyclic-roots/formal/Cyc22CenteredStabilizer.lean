module

public import Cyc22CenteredFilter
import Mathlib.Data.Fintype.Card

/-! Pure powers exclude mixed stabilizers; the two obstructions use different shores. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter

private theorem fixed_multiple (s : Spin) (U : Shore) (h : turn s U = U) (n : ℕ) :
    turn (n • s) U = U := by
  induction n with
  | zero => rw [zero_smul, turn_zero]
  | succ n ih => rw [succ_nsmul, turn_add, h, ih]

private theorem fifth (s : Spin) : (5 : ℕ) • s = ((0, s.2) : Spin) := by
  apply Prod.ext
  · change (5 : ℕ) • s.1 = 0
    rw [nsmul_eq_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul]
  · change (5 : ℕ) • s.2 = s.2
    rw [nsmul_eq_mul, show ((5 : ℕ) : ZMod 2) = 1 by decide, one_mul]

private theorem sixth (s : Spin) : (6 : ℕ) • s = ((s.1, 0) : Spin) := by
  apply Prod.ext
  · change (6 : ℕ) • s.1 = s.1
    rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 5) = 1 by decide, one_mul]
  · change (6 : ℕ) • s.2 = 0
    rw [nsmul_eq_mul, show ((6 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

/-- Invariance under the pure flip forces both points at every occupied residue. -/
theorem flip_size {U : Shore} (h : turn (0, 1) U = U) :
    U.card = 2 * (occupied U).card := by
  have eq : occupied (slice U 0) = occupied U := by
    apply Finset.ext
    intro x
    rw [mem_occupied, mem_occupied U]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨i, ((mem_slice _ _ _).mp hi).1, he⟩
    · rintro ⟨i, hi, rfl⟩
      rcases bit_cases (c22OrbitParity i) with hb | hb
      · exact ⟨i, (mem_slice _ _ _).mpr ⟨hi, hb⟩, rfl⟩
      · have hj : spinSite (0, 1) i ∈ turn (0, 1) U :=
          (mem_turn _ _ _).mpr ⟨i, hi, rfl⟩
        rw [h] at hj
        refine ⟨spinSite (0, 1) i, (mem_slice _ _ _).mpr ⟨hj, ?_⟩, ?_⟩
        · simpa only [spinSite_bit, hb] using (show (1 : ZMod 2) + 1 = 0 by decide)
        · rw [spinSite_residue]
          change slope 0 * _ = _
          rw [slope_zero, one_mul]
  have e := turn_slice (0, 1) U 0
  rw [h, zero_add] at e
  have h₁ : (slice U 1).card = (slice U 0).card := by
    rw [e, turn_card]
  have h₀ := slice_occupied U 0
  rw [eq] at h₀
  have total := slice_total U
  omega

private theorem bit_must_vanish {s : Spin} {U : Shore} (h : turn s U = U)
    (guard : U.card ≠ 2 * (occupied U).card) : s.2 = 0 := by
  rcases bit_cases s.2 with hz | ho
  · exact hz
  · have hf := fixed_multiple s U h 5
    rw [fifth, ho] at hf
    exact (guard (flip_size hf)).elim

private theorem all_slopes {s : Spin} {U : Shore} (h : turn s U = U)
    (hne : s.1 ≠ 0) (a : ZMod 5) : turn (a, 0) U = U := by
  have hs := fixed_multiple s U h 6
  rw [sixth] at hs
  obtain ⟨n, hn⟩ := scale_reach hne a
  have hm : n • ((s.1, 0) : Spin) = (a, 0) := by
    apply Prod.ext
    · exact hn
    · exact smul_zero n
  rw [← hm]
  exact fixed_multiple _ _ hs n

private theorem occupied_stable {U : Shore} (h : ∀ t : ZMod 5, turn (t, 0) U = U)
    (a : ZMod 5) {x : ZMod 11} (hx : x ∈ occupied U) : slope a * x ∈ occupied U := by
  have e := turn_occupied (a, 0) U
  rw [h a] at e
  rw [e]
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

private theorem no_small_stable (S : Finset (ZMod 11)) (lo : 1 < S.card)
    (hi : S.card < 5) (h : ∀ a x, x ∈ S → slope a * x ∈ S) : False := by
  have hex : ∃ x ∈ S, x ≠ 0 := by
    by_contra hg
    have hs : S ⊆ ({0} : Finset (ZMod 11)) := by
      intro x hx
      apply Finset.mem_singleton.mpr
      by_contra hz
      exact hg ⟨x, hx, hz⟩
    have he := Finset.card_le_card hs
    rw [Finset.card_singleton] at he
    omega
  obtain ⟨x, hx, hz⟩ := hex
  let f : ZMod 5 → ZMod 11 := fun t => slope t * x
  have inj : Function.Injective f := fun _ _ e => slope_injective (mul_right_cancel₀ hz e)
  have sub : Finset.univ.image f ⊆ S := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact h a x hx
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ZMod.card] at bound
  omega

theorem first_free {s : Spin} {U : Shore} (h : turn s U = U)
    (hu : U.card = 9) (hm : majority U = 6) : s = 0 := by
  apply Prod.ext
  · change s.1 = 0
    by_contra hs
    have ex : ∃ b : ZMod 2, (slice U b).card = 3 := by
      have ha := slice_total U
      have hb := slice_majority U
      rcases le_total (slice U 0).card (slice U 1).card with hle | hle
      · rw [max_eq_right hle] at hb
        exact ⟨0, by omega⟩
      · rw [max_eq_left hle] at hb
        exact ⟨1, by omega⟩
    obtain ⟨b, hb⟩ := ex
    have hel : (occupied (slice U b)).card = 3 :=
      (slice_occupied U b).trans hb
    have stable (a : ZMod 5) : turn (a, 0) (slice U b) = slice U b := by
      have he := turn_slice (a, 0) U b
      rw [all_slopes h hs a, add_zero] at he
      exact he.symm
    apply no_small_stable (occupied (slice U b)) (by omega) (by omega)
    exact fun a _ hx => occupied_stable stable a hx
  · exact bit_must_vanish h (by omega)

/-- Residues absent from the given column mask. -/
@[expose] def missing (V : Shore) : Finset (ZMod 11) := Finset.univ \ occupied V

theorem one_double_occupied {V : Shore} (hv : V.card = 10) (hd : doubles V = 1) :
    (occupied V).card = 9 := by
  unfold doubles at hd
  rw [occupied_card]
  omega

theorem one_double_missing {V : Shore} (hv : V.card = 10) (hd : doubles V = 1) :
    (missing V).card = 2 := by
  rw [missing, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    ZMod.card, one_double_occupied hv hd]

theorem second_free {s : Spin} {V : Shore} (h : turn s V = V)
    (hv : V.card = 10) (hd : doubles V = 1) : s = 0 := by
  apply Prod.ext
  · change s.1 = 0
    by_contra hs
    have hm := one_double_missing hv hd
    apply no_small_stable (missing V) (by omega) (by omega)
    intro a x hx
    unfold missing at hx ⊢
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hy
    have back := occupied_stable (all_slopes h hs) (-a) hy
    rw [← mul_assoc, ← slope_add, neg_add_cancel, slope_zero, one_mul] at back
    exact (Finset.mem_sdiff.mp hx).2 back
  · have ho := one_double_occupied hv hd
    exact bit_must_vanish h (by omega)

theorem stabilizer_trivial (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q)
    {g : Spins} (hg : act g p = p) : g = 0 := by
  rw [centered, Finset.mem_filter] at hp
  obtain ⟨hs, _, _, hm, hd⟩ := (mem_oneSites q p).mp hp.1
  obtain ⟨hu, hv⟩ := mem_shape.mp hs
  apply Prod.ext
  · exact first_free (s := g.1) (U := p.1) (congrArg Prod.fst hg) hu hm
  · exact second_free (s := g.2) (V := p.2) (congrArg Prod.snd hg) hv hd

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
