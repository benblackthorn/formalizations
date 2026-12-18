module

public import ConductorDescent.SmallNorm.TenShapes
public import ConductorDescent.SmallNorm.ExteriorParity
public import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.ShortLengths
import ConductorDescent.Boundary.Splitting

/-!
# Recovering an exterior block

The exterior sublist of the completed row vanishes. Its length
is at most seven, so it has at most two labels. Once parity rules
out length six, a nonempty exterior sublist is a single cycle.
Reading that cycle in order recovers the relative exponents.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {k p d s : ℕ} {X Y Z : Multiset ℂ} {ξ : ℂ} {W : Word}
  {G : Type u} [Fintype G] {B : G → ℂ} {D : Fin d → ℕ}

private theorem base_labels (legal : AllLetters 105 X) :
    (powerImage 105 X).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  exact (legal a ha).trans (legal b hb).symm

private theorem outside_labels (ho : Odd k) (least : 3 = k.minFac)
    (cyc : Cycles k X) (bound : X.card ≤ 7) :
    (powerImage 105 X).card ≤ 2 := by
  by_cases nil : X.card = 0
  · simp [Multiset.card_eq_zero.mp nil, powerImage]
  rcases Nat.even_or_odd X.card with even | odd
  · obtain ⟨a, b, ap, bp, lo, le, sum, form⟩ :=
      sorted_two ho least cyc (by omega) even (by omega)
    obtain ⟨n, hn⟩ := even
    obtain rfl : a = 3 := by omega
    obtain rfl : b = 3 := by omega
    exact form.labels ap bp (by decide) (by decide)
  obtain ⟨pp, _, a, _, eq⟩ := Interval.one_of_odd ho least cyc odd (by omega)
  have test : ∀ n : Fin 8, n.val.Prime → Odd n.val → n.val ∣ 105 := by decide
  have dv : X.card ∣ 105 := test ⟨X.card, Nat.lt_succ_of_le bound⟩ pp odd
  rw [eq]
  exact (labels_cycle pp dv a).trans (by decide)

private theorem outside_split (ho : Odd k) (least : 3 = k.minFac) (legal : AllLetters k (X + Y))
    (zero : (X + Y).sum = 0) (few : (powerImage 105 (X + Y)).card ≤ 9)
    (out : ∀ x ∈ X, x ^ 105 ≠ 1) (base : AllLetters 105 Y) (bound : X.card ≤ 7) :
    Cycles k X := by
  have van := base_coset_zero ho legal zero few
  let F (z : ℂ) := if z ^ 105 = 1 then z else 0
  have left : X.map F = X.map (fun _ => 0) :=
    Multiset.map_congr rfl (fun z hz => ite_eq_right (out z hz))
  have right : Y.map F = Y.map id :=
    Multiset.map_congr rfl (fun z hz => ite_eq_left (base z hz))
  change ((X + Y).map F).sum = 0 at van
  rw [Multiset.map_add, left, right, Multiset.sum_add, Multiset.map_id] at van
  simp at van
  rw [Multiset.sum_add, van, add_zero] at zero
  exact short_zero_cycles ho least _ (fun z hz => legal z (Multiset.mem_add.mpr (.inl hz)))
    (by omega) zero

private theorem recover (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (cyc : Cycles k X) (out : ∀ x ∈ X, x ^ 105 ≠ 1)
    (len : X.card = p) (small : p ≤ 7) (odd : Odd p) (step : 105 = s * p) :
    ∃ z, Eight.External z ∧ X = (outsideBlock s p).map (Eight.read ξ z) := by
  obtain ⟨pp, _, a, ha, eq⟩ := Interval.one_of_odd ho least cyc (len.symm ▸ odd) (by omega)
  rw [len] at pp eq
  have : NeZero p := ⟨pp.ne_zero⟩
  have hit : a ∈ X := by
    rw [eq, cycle_generator (h.pow (by decide) step), rowBag]
    exact Multiset.mem_map.mpr ⟨0, mem_univ_val _, by simp⟩
  refine ⟨a, ⟨Eight.root_unit ho.pos ha, out a hit⟩, ?_⟩
  rw [eq, cycle_generator (h.pow (by decide) step), outsideBlock, rowBag, bag, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  have low : s * i.val < 105 := by
    have size := Nat.mul_le_mul_left s i.isLt
    have pos : 0 < s := by by_contra! lo; rw [Nat.eq_zero_of_le_zero lo, zero_mul] at step; omega
    rw [Nat.mul_succ, ← step] at size
    omega
  rw [Function.comp_apply, Eight.read, ite_eq_right (by omega : (105 + s * i.val) / 105 ≠ 0),
    Nat.add_mod_left, Nat.mod_eq_of_lt low, pow_mul]

private theorem single_read (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (cyc : Cycles k X) (out : ∀ x ∈ X, x ^ 105 ≠ 1)
    (len : X.card = (exterior W).card) (single : Single W) :
    ∃ z, Eight.External z ∧ X = (exterior W).map (Eight.read ξ z) := by
  rcases single with e | e | e | e <;> rw [e] at len ⊢
  · exact ⟨-1, Eight.spare, by rw [Multiset.map_zero]; exact Multiset.card_eq_zero.mp len⟩
  all_goals
    rw [outsideBlock_card] at len
    exact recover h ho least cyc out len (by decide) (by decide) rfl

theorem Completion.recover (mark : Completion k B ξ D) (ho : Odd k) (least : 3 = k.minFac)
    (row : IsRow k B) (few : (powerImage 105 (rowBag B)).card ≤ 5)
    (bound : (exterior W).card ≤ 7) (t : Fin 10 ≃ G)
    (read : ∀ i, Reads ξ (plain W i) (B (t i))) :
    (powerImage 105 (rowBag B)).card ≤ 3 ∧
    (Single W → ∃ z, Eight.External z ∧ rowBag B = rowBag (fun i => Eight.read ξ z (W i))) := by
  let U := (univ : Finset (Fin 10)).val
  let E := fun i => 105 ≤ W i
  let V := U.filter E
  let R := U.filter (fun i => ¬ E i)
  let X := V.map (B ∘ t)
  let Y := R.map (B ∘ t)
  have parts : V + R = U := Multiset.filter_add_not E U
  have ids : V.map W = exterior W := by rw [exterior, bag, Multiset.filter_map]; rfl
  have len : X.card = (exterior W).card := by rw [← ids, Multiset.card_map, Multiset.card_map]
  have eq : X + Y = rowBag B := by
    dsimp only [X, Y]
    rw [← Multiset.map_add, parts, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    rfl
  have out (z) (hz : z ∈ X) : z ^ 105 ≠ 1 := by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
    have lo : 105 ≤ W i := (Multiset.mem_filter.mp hi).2
    simpa only [Function.comp_apply, Reads, plain, min_eq_right lo,
      ite_eq_right (by decide : ¬105 < 105)] using read i
  have base (i) (hi : i ∈ R) : B (t i) = ξ ^ W i := by
    have lo : W i < 105 := not_le.mp (Multiset.mem_filter.mp hi).2
    simpa only [Reads, plain, min_eq_left lo.le, ite_eq_left lo] using read i
  have legal : AllLetters 105 Y := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
    rw [Function.comp_apply, base i hi]
    exact letter_pow mark.root.pow_eq_one
  have low := len.trans_le bound
  have cyc : Cycles k X := by
    apply outside_split ho least (Y := Y + marks ξ D) _ _ _ out _ low
    · rw [← add_assoc, eq]
      exact fun z hz => (Multiset.mem_add.mp hz).elim (letters_rowBag _ row z) (mark.legal z)
    · rw [← add_assoc, eq, Multiset.sum_add]
      exact mark.sum
    · rw [← add_assoc, eq]
      have := labels_add 105 (rowBag B) (marks ξ D)
      have := base_labels mark.base
      omega
    exact fun z hz => (Multiset.mem_add.mp hz).elim (legal z) (mark.base z)
  constructor
  · rw [← eq]
    exact (labels_add _ _ _).trans (Nat.add_le_add (outside_labels ho least cyc low)
      (base_labels legal))
  intro single
  obtain ⟨z, hz, restore⟩ := single_read mark.root ho least cyc out len single
  refine ⟨z, hz, ?_⟩
  rw [← eq, rowBag]
  change X + Y = U.map (fun i => Eight.read ξ z (W i))
  rw [← parts, Multiset.map_add, restore, ← ids, Multiset.map_map]
  refine congrArg (_ + ·) (Multiset.map_congr rfl (fun i hi => ?_))
  have lo : W i < 105 := not_le.mp (Multiset.mem_filter.mp hi).2
  rw [Function.comp_apply, base i hi, Eight.read_base _ _ lo]

end ConductorDescent.SmallNorm.Time.Ten
