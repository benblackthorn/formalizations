module

public import ConductorDescent.Applications.PrimeBlocks
import ConductorDescent.Interval.Realization

/-!
# Matching the sites in a collection of partial prime blocks

Represent each letter by its block and its value within that block.
This keeps repeated letters in different blocks distinct. Within
a block the letters are distinct and have a prescribed power.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {m n r : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}
  {p : Fin n → ℕ} {a : Fin n → ℂ}

/-- An occurrence partition, allowing incomplete prime cycles. -/
structure IndexedBlocks (m : ℕ) (A : G → ℂ) (p : Fin n → ℕ) (a : Fin n → ℂ) where
  /-- Index of the partial prime block containing the occurrence at each site. -/
  site : G → Fin n
  prime : ∀ i, (p i).Prime
  divides : ∀ i, p i ∣ m
  nz : ∀ i, a i ≠ 0
  fixed : ∀ x i, site x = i → A x ^ p i = a i ^ p i
  injective : ∀ x y, site x = site y → A x = A y → x = y

/-- A bag of distinct letters with prescribed power. -/
@[expose]
def PartialBlock (r : ℕ) (z : ℂ) (X : Multiset ℂ) : Prop :=
  X.Nodup ∧ ∀ x ∈ X, x ^ r = z ^ r

theorem full_block (rp : r.Prime) {z : ℂ} (nz : z ≠ 0) :
    PartialBlock r z (cycleBag r z) :=
  ⟨Multiset.Nodup.map (cycle_entry_injective rp nz) univ.nodup, fun _ h => cycle_power rp h⟩

/-- Allocate the prescribed blocks to disjoint sets of sites. -/
theorem index_blocks (pr : ∀ i, (p i).Prime) (dv : ∀ i, p i ∣ m)
    (nz : ∀ i, a i ≠ 0) (X : Fin n → Multiset ℂ)
    (blocks : ∀ i, PartialBlock (p i) (a i) (X i)) (eq : rowBag A = ∑ i, X i) :
    Nonempty (IndexedBlocks m A p a) := by
  let I := Σ i, ↥(X i).toFinset
  let F := fun y : I => y.2.val
  have same : rowBag A = rowBag F := by
    rw [eq]
    ext z
    rw [Multiset.count_sum', Interval.count_rowBag, occurrences, card_filter, Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    change _ = ∑ y : ↥(X i).toFinset, if y.val = z then 1 else 0
    rw [← sum_subtype (X i).toFinset (fun _ => Iff.rfl) (fun y => if y = z then 1 else 0)]
    have h := Multiset.nodup_iff_count_le_one.mp (blocks i).1 z
    by_cases mem : z ∈ X i
    · have := Multiset.count_pos.mpr mem
      simp only [sum_ite_eq', Multiset.mem_toFinset.mpr mem, ite_true]
      omega
    simp [mem]
  obtain ⟨e, act⟩ := Interval.match_bags same
  refine ⟨fun x => (e x).1, pr, dv, nz, ?_, ?_⟩
  · intro x i h
    subst i
    rw [← act]
    exact (blocks _).2 _ (Multiset.mem_toFinset.mp (e x).2.property)
  intro x y idx same
  apply e.injective
  rw [← act, ← act] at same
  generalize e x = s at idx same ⊢
  generalize e y = t at idx same ⊢
  obtain ⟨i, a⟩ := s
  obtain ⟨j, b⟩ := t
  change i = j at idx
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext same)

namespace IndexedBlocks

variable (L : IndexedBlocks m A p a)

omit [Fintype G] in
theorem powered (x : G) : A x ^ m = a (L.site x) ^ m := by
  obtain ⟨r, h⟩ := L.divides (L.site x)
  have eq := congrArg (fun z : ℂ => z ^ r) (L.fixed x _ rfl)
  rwa [← pow_mul, ← pow_mul, ← h] at eq

theorem block (i : Fin n) :
    PrimeBlock A (p i) (univ.filter fun x => L.site x = i) := by
  constructor
  · intro x hx y hy
    exact L.injective x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  intro x hx y hy
  exact (L.fixed x i (mem_filter.mp hx).2).trans (L.fixed y i (mem_filter.mp hy).2).symm

end IndexedBlocks

end ConductorDescent.SmallNorm
