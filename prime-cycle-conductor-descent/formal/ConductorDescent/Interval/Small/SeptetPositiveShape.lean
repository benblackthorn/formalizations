module

public import ConductorDescent.Interval.Small.SeptetTotals

/-!
# Two triangles and a singleton
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


/-- Every repeated mth power occurs exactly three times, with d such powers. -/
@[expose]
def Triples (m d : ℕ) (A : G → ℂ) : Prop :=
  ∃ S : Finset ℂ, S.card = d ∧ (∀ z ∈ S, powerCount m z (rowBag A) = 3) ∧
    (∀ z ∉ S, powerCount m z (rowBag A) ≤ 1)

/-- One triangle has phase label one and the other does not.
When `3 ∣ m` the singleton makes the two multiplicities four and three. -/
@[expose]
def Split (k m : ℕ) (A : G → ℂ) : Prop :=
  ∃ a ∈ roots k, ∃ b ∈ roots k, a ^ m ≠ 1 ∧ b ^ m = 1 ∧
    rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)

/-- Both triangle phases give the same nonidentity label.
When `3 ∣ m` the two multiplicities are six and one. -/
@[expose]
def Six (k m : ℕ) (A : G → ℂ) : Prop :=
  ∃ a ∈ roots k, ∃ b ∈ roots k, a ^ m ≠ 1 ∧ b ^ m = a ^ m ∧
    rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)

variable {a b z : ℂ}

theorem positive_counts (tm : 3 ∣ m)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)) (z : ℂ) :
    powerCount m z (rowBag A) =
      (if 1 = z then 1 else 0) + ((if a ^ m = z then 3 else 0) + (if b ^ m = z then 3 else 0)) := by
  rw [eq, powerCount_add, powerCount_add, count_full (by decide) tm, count_full (by decide) tm]
  simp [powerCount, Multiset.count_singleton, eq_comm]

theorem positive_score (hk : 0 < k) (tm : 3 ∣ m) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)) :
    score m A = 19 + (if a ^ m = 1 then 6 else 0) + (if b ^ m = 1 then 6 else 0) +
      (if a ^ m = b ^ m then 18 else 0) := by
  rw [score, eq, links_left, links_left, links_block (full_block (by decide)
    (letter_ne_zero hk.ne' ha)) tm, links_block (full_block (by decide)
    (letter_ne_zero hk.ne' hb)) tm, card_cycleBag, card_cycleBag, ← eq]
  have one : links m 1 {1} (rowBag A) = powerCount m 1 (rowBag A) := by simp [links]
  rw [one]
  simp only [div_one, positive_counts tm eq, eq_comm (a := (1 : ℂ)),
    eq_comm (a := b ^ m) (b := a ^ m), ite_true]
  split_ifs <;> omega

theorem positive_shape (hk : 0 < k) (n : Fintype.card G = 7) (tm : 3 ∣ m)
    (pos : Double k 3 3 A) :
    (score m A = 19 ∧ Triples m 2 A) ∨ (score m A = 25 ∧ Split k m A) ∨
    (score m A = 37 ∧ Six k m A) ∨ score m A = 49 := by
  obtain ⟨a, ha, b, hb, eq⟩ := pos.plus (by omega)
  have score := positive_score hk tm ha hb eq
  by_cases x : a ^ m = 1
  · by_cases y : b ^ m = 1
    · exact .inr (.inr (.inr (by simpa [x,y] using score)))
    refine .inr (.inl ⟨by simpa [x,y,Ne.symm y] using score,b,hb,a,ha,y,x,?_⟩)
    rw [eq, add_comm (cycleBag 3 a)]
  by_cases y : b ^ m = 1
  · exact .inr (.inl ⟨by simpa [x,y] using score,a,ha,b,hb,x,y,eq⟩)
  by_cases same : a ^ m = b ^ m
  · exact .inr (.inr (.inl ⟨by simpa [same,y] using score,a,ha,b,hb,x,same.symm,eq⟩))
  refine .inl ⟨by simpa [x,y,same] using score,{a ^ m,b ^ m},by simp [same],?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;>
      simp [positive_counts tm eq,Ne.symm x,Ne.symm y,same,Ne.symm same]
  intro z hz
  simp only [mem_insert,mem_singleton,not_or] at hz
  rw [positive_counts tm eq, ite_eq_right (Ne.symm hz.1), ite_eq_right (Ne.symm hz.2)]
  split <;> decide

end ConductorDescent.Interval.Small.Septet
