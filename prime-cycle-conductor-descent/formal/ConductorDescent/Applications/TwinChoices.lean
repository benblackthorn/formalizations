module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.OrbitArrays
public import ConductorDescent.Applications.TwinSpread
public import ConductorDescent.Applications.TwinPlacement

/-!
# Reading the signs on a prescribed set

The running cardinality is the address of a selected
site within the mask. Read the subset bit at that address
to decide the sign.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Motion DigitCheck

open Triples

/-- A sign on each indicated site, zero elsewhere. -/
structure Signs (S : Part) (v : Coeffs) : Prop where
  sign : ∀ i ∈ S, v i = 1 ∨ v i = -1
  outside : ∀ i ∉ S, v i = 0

/-- Positive sites of a sign word. -/
@[expose]
def positive (v : Coeffs) : Part := Finset.univ.filter fun i => v i = 1

variable {s : ℕ → ℕ} {p w k o i : ℕ} {v : Coeffs}

theorem active_size (s : ℕ → ℕ) (p : ℕ) : Solo.count (maskColumn s p) 29 = (read s p).card := by
  rw [Solo.count_sum, OddCatalog.sum_sites, Triples.read, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold maskColumn
  cases (s i.val).testBit p <;> rfl

theorem active_mem (s : ℕ → ℕ) (p : ℕ) (hi : i < 29) :
    maskColumn s p i = true ↔ (i : ZMod 29) ∈ read s p := by
  rw [maskColumn, mem_read, ZMod.val_natCast_of_lt hi]

theorem walk_count (hp : p < OddCatalog.width) (hi : i < 29) {u : ℕ} (hu : u < 30) :
    (OddCatalog.walk 30 s (fun _ => 1) i u).testBit p = true ↔
      Solo.count (maskColumn s p) i = u := by
  have hh (j) : Solo.count (maskColumn s p) j ≤ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Solo.count]
      cases maskColumn s p j <;> simp <;> omega
  rw [OddCatalog.walk_bit hp (by simp) hu]
  have he : (∑ j ∈ Finset.range i, if (s j).testBit p then 1 else 0) =
      Solo.count (maskColumn s p) i := by
    rw [Solo.count_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold maskColumn
    cases (s j).testBit p <;> rfl
  rw [he, Nat.mod_eq_of_lt ((hh i).trans_lt (by omega))]

private theorem good (hp : p < w) (hw : w ≤ OddCatalog.width) (hk : k < 30)
    (ho : o < Solo.weightCard k (k / 2)) (hi : i < 29)
    (hc : Solo.count (maskColumn s p) i < k) :
    (Plane.anyBit (fun u =>
      repeatBits w (Solo.weightCard k (k / 2)) (OddCatalog.walk 30 s (fun _ => 1) i u) &&&
      spread w k (k / 2) u) k).testBit (o * w + p) =
      (Solo.chooseMask k (k / 2) (Solo.count (maskColumn s p) i)).testBit o := by
  rw [Bool.eq_iff_iff, Plane.anyBit_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    rw [Nat.testBit_and, Bool.and_eq_true, repeat_bit hp ho, spread_bit hp,
      walk_count (hp.trans_le hw) hi (hu.trans hk)] at he
    rw [he.1]
    exact he.2
  intro he
  refine ⟨_, hc, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, repeat_bit hp ho, spread_bit hp,
    walk_count (hp.trans_le hw) hi (hc.trans hk)]
  exact ⟨rfl, he⟩

theorem Signs.choose (h : Signs (read s p) v) (hp : p < w) (hw : w ≤ OddCatalog.width)
    (hk : k < 30) (hs : (read s p).card = k) (hv : (positive v).card = k / 2) :
    ∃ o < Solo.weightCard k (k / 2), ∀ i < 29,
      coeff w p o (choices w k s i) = v i := by
  let a (i : ℕ) := decide (v i = 1)
  have ha : Solo.count a 29 = k / 2 := by
    rw [Solo.count_sum, OddCatalog.sum_sites, ← hv, positive, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : v i = 1 <;> simp [a, hi]
  have he : ∀ i < 29, a i = true → maskColumn s p i = true := by
    intro i hi hh
    apply (active_mem _ _ hi).mpr
    by_contra hn
    have hu : v i = 1 := of_decide_eq_true hh
    exact (by decide : (0 : ZMod 5) ≠ 1) ((h.outside _ hn).symm.trans hu)
  have hh := Solo.coverage he
  rw [active_size, hs, ha] at hh
  obtain ⟨o, ho, ht⟩ := hh
  refine ⟨o, ho, fun i hi => ?_⟩
  rw [choices, OddCatalog.small_eq, coeff, Lanes.atBit, Nat.testBit_xor, Nat.zero_testBit,
    repeat_bit hp ho]
  cases hm : (s i).testBit p
  · rw [h.outside _ (mt (active_mem _ _ hi).mpr (Bool.eq_false_iff.mp hm))]
    rfl
  have hc := Solo.index_lt hi (show maskColumn s p i = true from hm)
  rw [active_size, hs] at hc
  rw [good hp hw hk ho hi hc, ht _ hi hm]
  rcases h.sign _ ((active_mem _ _ hi).mp hm) with hx | hx <;>
    rw [show a i = decide (v i = 1) from rfl, hx] <;> decide

end ConductorDescent.Twin
