module

public import ConductorDescent.SmallNorm.TimeAlphabet
public import ConductorDescent.Applications.LengthCycles
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.Realization

/-!
# Coding full cycles

Each base letter has its unique exponent. The value 105 denotes
an external letter. For a full cycle the codes are determined by
a single offset, as long as its length divides 105. Equal bags of
codes can then be matched on the original positions.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

universe u

variable {ξ a : ℂ} {n d s p k : ℕ} {D : Fin d → ℕ} {X : Multiset ℂ}

/-- The unique exponent in the base or the external code. -/
noncomputable def code (ξ z : ℂ) : ℕ := by
  classical
  exact if h : ∃ i : Fin 105, ξ ^ i.val = z then h.choose.val else 105

/-- Code each occurrence separately. -/
@[expose]
noncomputable def codes (ξ : ℂ) (X : Multiset ℂ) : Multiset ℕ :=
  X.map (code ξ)

/-- The bag of a finite word. -/
@[expose]
def bag (W : Fin n → ℕ) : Multiset ℕ := univ.val.map W

/-- One full coded cycle. -/
@[expose]
def block (p : ℕ) (x : Fin (s + 1)) : Multiset ℕ :=
  bag (fun i : Fin p => free x i.val)

/-- A coded decomposition involving only the three small primes. -/
inductive Blocks : Multiset ℕ → Prop where
  | nil : Blocks 0
  | tri (x : Fin (35 + 1)) {Y} : Blocks Y → Blocks (block 3 x + Y)
  | pent (x : Fin (21 + 1)) {Y} : Blocks Y → Blocks (block 5 x + Y)
  | sept (x : Fin (15 + 1)) {Y} : Blocks Y → Blocks (block 7 x + Y)

theorem code_exponent (h : IsPrimitiveRoot ξ 105) {i : ℕ} (lo : i < 105) :
    code ξ (ξ ^ i) = i := by
  classical
  have hit : ∃ j : Fin 105, ξ ^ j.val = ξ ^ i := ⟨⟨i, lo⟩, rfl⟩
  rw [code, dite_eq_left hit]
  exact h.pow_inj hit.choose.isLt lo hit.choose_spec

theorem code_outside (h : IsPrimitiveRoot ξ 105) {z : ℂ} (miss : z ^ 105 ≠ 1) :
    code ξ z = 105 := by
  have out : ¬ ∃ j : Fin 105, ξ ^ j.val = z := by
    rintro ⟨i, rfl⟩
    exact miss (letter_pow h.pow_eq_one)
  rw [code, dite_eq_right out]

theorem code_reads (h : IsPrimitiveRoot ξ 105) (z : ℂ) : Reads ξ (code ξ z) z := by
  by_cases inside : z ^ 105 = 1
  · obtain ⟨i, hi, rfl⟩ := h.eq_pow_of_pow_eq_one inside
    rw [code_exponent h hi, Reads, ite_eq_left hi]
  rw [code_outside h inside, Reads, ite_eq_right (by decide)]
  exact inside

theorem codes_add (ξ : ℂ) (X Y : Multiset ℂ) :
    codes ξ (X + Y) = codes ξ X + codes ξ Y := Multiset.map_add _ _ _

theorem codes_marks (h : IsPrimitiveRoot ξ 105) (small : ∀ i, D i < 105) :
    codes ξ (marks ξ D) = bag D := by
  rw [codes, marks, rowBag, Multiset.map_map]
  rw [bag]
  apply Multiset.map_congr rfl
  intro i _
  simp only [Function.comp_apply, code_exponent h (small i)]

theorem codes_match {G : Type u} [Fintype G] {B : G → ℂ} {W : Fin n → ℕ}
    (h : IsPrimitiveRoot ξ 105) (eq : codes ξ (rowBag B) = bag W) :
    ∃ t : Fin n ≃ G, ∀ i, Reads ξ (W i) (B (t i)) := by
  have cast := congrArg (Multiset.map (fun i : ℕ => (i : ℂ))) eq.symm
  rw [bag, codes, rowBag, Multiset.map_map, Multiset.map_map, Multiset.map_map] at cast
  obtain ⟨t, ht⟩ := Interval.match_bags (A := fun i => (W i : ℂ))
    (B := fun i => (code ξ (B i) : ℂ)) cast
  refine ⟨t, fun i => ?_⟩
  rw [← Nat.cast_injective (R := ℂ) (ht i)]
  exact code_reads h _

theorem codes_card (ξ : ℂ) (X : Multiset ℂ) : (codes ξ X).card = X.card :=
  Multiset.card_map _ _

theorem bag_card (W : Fin n → ℕ) : (bag W).card = n := by simp [bag]

theorem block_card (p : ℕ) (x : Fin (s + 1)) : (block p x).card = p := bag_card _

private theorem cycle_codes (h : IsPrimitiveRoot ξ 105) (pp : p.Prime) (step : s * p = 105)
    (nz : a ≠ 0) : ∃ x : Fin (s + 1), codes ξ (cycleBag p a) = block p x := by
  have : NeZero p := ⟨pp.ne_zero⟩
  have pos : 0 < s := by by_contra! le; rw [Nat.eq_zero_of_le_zero le, zero_mul] at step; omega
  by_cases hit : a ^ 105 = 1
  · obtain ⟨i, _, rfl⟩ := h.eq_pow_of_pow_eq_one hit
    let x : Fin (s + 1) := ⟨i % s, by have := Nat.mod_lt i pos; omega⟩
    have hx : x.val < s := Nat.mod_lt i pos
    have eq : (ξ ^ i) ^ p = (ξ ^ x.val) ^ p := by
      rw [pow_right_comm, pow_right_comm ξ x.val]
      exact (mod_power (h.pow (by decide) ((mul_comm _ _).trans step).symm) _).symm
    refine ⟨x, ?_⟩
    rw [Eight.cycle_by_power pp nz (pow_ne_zero _ (h.ne_zero (by decide))) eq,
      cycle_generator (h.pow (by decide) step.symm), codes, rowBag, Multiset.map_map, block, bag]
    apply Multiset.map_congr rfl
    intro j _
    have low : x.val + s * j.val < 105 := by
      have lim := Nat.mul_le_mul_left s j.isLt
      rw [Nat.mul_succ, step] at lim
      omega
    simp only [Function.comp_apply, ← pow_mul, ← pow_add, code_exponent h low, free,
      ite_eq_left hx]
  let x : Fin (s + 1) := ⟨s, by omega⟩
  refine ⟨x, ?_⟩
  rw [cycle_generator (h.pow (by decide) step.symm), codes, rowBag, Multiset.map_map, block, bag]
  apply Multiset.map_congr rfl
  intro j _
  have miss : (a * (ξ ^ s) ^ j.val) ^ 105 ≠ 1 := by
    rwa [mul_pow, pow_right_comm (ξ ^ s), pow_right_comm ξ s 105, h.pow_eq_one,
      one_pow, one_pow, mul_one]
  simp only [Function.comp_apply, code_outside h miss, free,
    ite_eq_right (show ¬ x.val < s from not_lt.mpr le_rfl)]

theorem code_blocks (h : IsPrimitiveRoot ξ 105) (hk : 0 < k)
    (split : LengthCycles k (fun q => q = 3 ∨ q = 5 ∨ q = 7) X) :
    Blocks (codes ξ X) := by
  induction split with
  | nil => rw [codes, Multiset.map_zero]; exact .nil
  | cons p a pp _ ha ok _ ih =>
    have nz := letter_ne_zero hk.ne' ha
    rw [codes_add]
    rcases ok with rfl | rfl | rfl
    · obtain ⟨x, eq⟩ := cycle_codes h pp (s := 35) rfl nz
      rw [eq]
      exact .tri x ih
    · obtain ⟨x, eq⟩ := cycle_codes h pp (s := 21) rfl nz
      rw [eq]
      exact .pent x ih
    obtain ⟨x, eq⟩ := cycle_codes h pp (s := 15) rfl nz
    rw [eq]
    exact .sept x ih

end ConductorDescent.SmallNorm.Time
