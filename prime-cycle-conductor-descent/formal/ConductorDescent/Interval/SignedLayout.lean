module

public import ConductorDescent.Interval.SignedBlocks
public import ConductorDescent.SmallNorm.IndexedBlocks

/-!
# Placing the three signed blocks

Indices zero and one have the repeated length. The site map takes
the value none at the extra singleton, if there is one.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

/-- The allowed lengths and singleton count at the two orders. -/
@[expose]
def Shape (n p q s : ℕ) : Prop :=
  (n = 16 ∧ p = 5 ∧ (q = 7 ∧ s = 0 ∨ q = 5 ∧ s = 1)) ∨
    (n = 18 ∧ (p = 7 ∧ q = 5 ∧ s = 0 ∨ p = 5 ∧ q = 7 ∧ s = 1))

/-- Two equal lengths followed by the remaining length. -/
@[expose]
def sizes (p q : ℕ) : Fin 3 → ℕ := ![p,p,q]

theorem Shape.one {n p q s : ℕ} (h : Shape n p q s) : s ≤ 1 := by
  unfold Shape at h
  omega

theorem Shape.only {n p q s : ℕ} (h : Shape n p q s) (i : Fin 3) :
    sizes p q i = 5 ∨ sizes p q i = 7 := by
  unfold Shape at h
  fin_cases i <;> simp [sizes] <;> omega

/-- A partition of the sites respecting the three partial cycles. -/
structure Layout (k : ℕ) {G : Type u} [Fintype G] (A : G → ℂ) where
  /-- Common nominal length of blocks zero and one. -/
  p : ℕ
  /-- Nominal length of the third block. -/
  q : ℕ
  /-- Number of singleton sites outside the three blocks, either zero or one. -/
  s : ℕ
  shape : Shape (Fintype.card G) p q s
  row : IsRow k A
  /-- A rotation for each block, specified up to a root of that block’s order. -/
  label : Fin 3 → ℂ
  letter : ∀ i, label i ∈ roots k
  /-- Block containing each site, with none for the possible singleton. -/
  site : G → Option (Fin 3)
  single : (univ.filter fun x => site x = none).card = s
  mark : ∀ x, site x = none → A x = 1
  fixed : ∀ i x, site x = some i → A x ^ sizes p q i = label i ^ sizes p q i
  width : ∀ i, (univ.filter fun x => site x = some i).card ≤ sizes p q i
  inj : ∀ i x y, site x = some i → site y = some i → A x = A y → x = y

namespace Layout

variable {k : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}

variable (L : Layout k A)

/-- The three disjoint classes of sites. -/
@[expose]
def block (i : Fin 3) : Finset G := univ.filter fun x => L.site x = some i

theorem inside {x : G} {i : Fin 3} : x ∈ L.block i ↔ L.site x = some i := by simp [block]

theorem allowed (i : Fin 3) : sizes L.p L.q i = 5 ∨ sizes L.p L.q i = 7 := L.shape.only i

theorem prime (i : Fin 3) : (sizes L.p L.q i).Prime := by
  rcases L.allowed i with h | h <;> rw [h] <;> decide

theorem divides (i : Fin 3) : sizes L.p L.q i ∣ 35 := by
  rcases L.allowed i with h | h <;> rw [h] <;> decide

theorem distinct (i : Fin 3) : PrimeBlock A (sizes L.p L.q i) (L.block i) :=
  ⟨fun x hx y hy => L.inj i x y (L.inside.mp hx) (L.inside.mp hy),
    fun _ hx _ hy => (L.fixed i _ (L.inside.mp hx)).trans (L.fixed i _ (L.inside.mp hy)).symm⟩

theorem projected {i : Fin 3} {x : G} (h : L.site x = some i) :
    A x ^ 35 = L.label i ^ 35 := by
  obtain ⟨m,e⟩ := L.divides i
  rw [e,pow_mul,pow_mul,L.fixed i x h]

theorem total : L.s + (L.block 0).card + (L.block 1).card + (L.block 2).card =
    Fintype.card G := by
  have count := sum_fiberwise univ L.site (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.sum_option,Fin.sum_univ_succ,
    univ_unique,sum_singleton,L.single,← add_assoc] at count
  exact count

theorem broad (i : Fin 3) : sizes L.p L.q i + L.s ≤ (L.block i).card + 1 := by
  have h := L.shape
  have e := L.total
  have w (j) : (L.block j).card ≤ sizes L.p L.q j := L.width j
  have a := w 0
  have b := w 1
  have c := w 2
  change (L.block 0).card ≤ L.p at a
  change (L.block 1).card ≤ L.p at b
  change (L.block 2).card ≤ L.q at c
  unfold Shape at h
  fin_cases i <;> norm_num [sizes] <;> omega

theorem nz (hk : 0 < k) (i : Fin 3) : L.label i ≠ 0 := letter_ne_zero hk.ne' (L.letter i)

end Layout

end ConductorDescent.Interval.SignedEven
