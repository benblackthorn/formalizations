module

public import ConductorDescent.Basic.LabelSets
public import ConductorDescent.SmallNorm.SevenRows
public import ConductorDescent.Applications.LengthCycles
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Interval.PowerImages

/-!
# Bounding the possible lengths using row labels

Taking mth powers collapses blocks whose lengths divide m. Only the
ordered ratios of different labels and the base label can occur at
a lag. A prime not dividing m needs as many labels as its length.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m p q : ℕ} {X Y : Multiset ℂ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- Different powers in a union of blocks count at most additively. -/
theorem labels_add (m : ℕ) (X Y : Multiset ℂ) :
    (powerImage m (X + Y)).card ≤ (powerImage m X).card + (powerImage m Y).card := by
  rw [powerImage, Multiset.map_add, Multiset.toFinset_add]
  exact card_union_le _ _

theorem labels_mono (m : ℕ) (sub : X ≤ Y) : powerImage m X ⊆ powerImage m Y := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_of_le sub ht))

theorem labels_cycle (qp : q.Prime) (dv : q ∣ m) (a : ℂ) :
    (powerImage m (cycleBag q a)).card ≤ 1 := by
  obtain ⟨h, rfl⟩ := dv
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  rw [pow_mul, pow_mul, cycle_power qp hz, cycle_power qp hw]

theorem labels_seventh (dv : 7 ∣ m) (S : Finset (Fin 7)) :
    (powerImage m (seventhBag S)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  exact (seventh_letters dv S z hz).trans (seventh_letters dv S w hw).symm

/-- Prime cycles coprime to the chosen exponent do not contract. -/
theorem labels_exact (hk : 0 < k) {a : ℂ} (ha : a ∈ roots k) (qp : q.Prime)
    (cop : q.Coprime m) : (powerImage m (cycleBag q a)).card = q := by
  have h : Set.InjOn (fun z : ℂ => z ^ m) ↑(cycleBag q a).toFinset := by
    intro x hx y hy eq
    have px := cycle_power qp (Multiset.mem_toFinset.mp hx)
    have py := cycle_power qp (Multiset.mem_toFinset.mp hy)
    exact Interval.equal_powers cop qp.pos (px.trans py.symm) eq
  have nodup : (cycleBag q a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective qp (letter_ne_zero hk.ne' ha)) univ.nodup
  rw [powerImage, Multiset.toFinset_map, card_image_of_injOn h,
    Multiset.toFinset_card_of_nodup nodup, card_cycleBag]

/-- A bound on the number of labels rules out all large primes coprime to m. -/
theorem restrict_lengths {P : ℕ → Prop} (hk : 0 < k) (cyc : Cycles k X)
    (cap : (powerImage m X).card ≤ p)
    (allowed : ∀ q : ℕ, q.Prime → q ∣ k → (q ∣ m ∨ q ≤ p) → P q) :
    LengthCycles k P X := by
  induction cyc with
  | nil => exact .nil
  | @cons q a qp qd ha Y _ ih =>
    have small := (card_le_card (labels_mono m (le_self_add :
      cycleBag q a ≤ cycleBag q a + Y))).trans cap
    refine .cons q a qp qd ha (allowed q qp qd ?_) (ih ?_)
    · by_cases dv : q ∣ m
      · exact .inl dv
      exact .inr ((labels_exact hk ha qp (qp.coprime_iff_not_dvd.mpr dv)).symm.trans_le small)
    exact (card_le_card (labels_mono m (le_add_self : Y ≤ cycleBag q a + Y))).trans cap

theorem ratios_bound {s : Finset ℂ} (h : s.card ≤ p) :
    (ratios s).card ≤ p * (p - 1) := by
  apply card_image_le.trans
  rw [offDiag_card, ← Nat.mul_sub_one]
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right h _)

omit [Group G] in
theorem ratio_hit (hk : 0 < k) (row : IsRow k A) (x y : G) (m : ℕ) :
    (A x * star (A y)) ^ m = 1 ∨
      (A x * star (A y)) ^ m ∈ ratios (powerImage m (rowBag A)) := by
  have mem (i : G) : A i ^ m ∈ powerImage m (rowBag A) := Multiset.mem_toFinset.mpr
    (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem A (mem_univ_val _)))
  rw [star_eq_inv hk.ne' (row y), ← div_eq_mul_inv, div_pow]
  by_cases eq : A x ^ m = A y ^ m
  · exact .inl (by rw [eq, div_self (pow_ne_zero m (letter_ne_zero hk.ne' (row y)))])
  exact .inr (mem_image.mpr ⟨(_, _), mem_offDiag.mpr ⟨mem x, mem y, eq⟩, rfl⟩)

/-- At most one base label and one for each ordered pair of different
block labels in either row. -/
theorem all_lag_labels (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (l : (powerImage m (rowBag A)).card ≤ p) (r : (powerImage m (rowBag B)).card ≤ q) :
    ∃ s : Finset ℂ, s.card ≤ p * (p - 1) + q * (q - 1) + 1 ∧
      ∀ t : G, powerImage m (rowBag (correctedList A B t)) ⊆ s := by
  let s := insert 1 (ratios (powerImage m (rowBag A)) ∪ ratios (powerImage m (rowBag B)))
  have size : s.card ≤ p * (p - 1) + q * (q - 1) + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (ratios_bound l) (ratios_bound r))))
  refine ⟨s, size, ?_⟩
  intro t z hz
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hv
  simp only [s, mem_insert, mem_union]
  rcases i with (_ | x) | (_ | x)
  · exact .inl (one_pow _)
  · exact (ratio_hit hk hA x (x * t) m).imp id Or.inl
  · exact .inl (one_pow _)
  · exact (ratio_hit hk hB x (x * t) m).imp id Or.inr

theorem lag_labels (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (l : (powerImage m (rowBag A)).card ≤ p) (r : (powerImage m (rowBag B)).card ≤ q)
    (t : G) : (powerImage m (rowBag (correctedList A B t))).card ≤
      p * (p - 1) + q * (q - 1) + 1 := by
  obtain ⟨_, size, sub⟩ := all_lag_labels hk hA hB l r
  exact (card_le_card (sub t)).trans size

end ConductorDescent.SmallNorm
