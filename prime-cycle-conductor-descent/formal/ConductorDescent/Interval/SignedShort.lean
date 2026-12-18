module

public import ConductorDescent.Interval.SignedPhase
public import ConductorDescent.Interval.PackSplit
public import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.AssemblyBags

/-!
# Reading the short cycles at a lag

An uncollapsed block supplies every label once. A collapsed block
contributes its entire length or zero. Each actual occurrence of one
in the first kind of block marks a distinct block in the other projection.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm Further.Range
open scoped Classical

universe u

variable {m k p : ℕ} {X : Multiset ℂ} {a z : ℂ}

theorem through (hk : 0 < k) (hp : p.Prime) (pm : ¬ p ∣ m) (ha : a ∈ roots k)
    (pow : (a ^ m) ^ p = 1) (zp : z ^ p = 1) : powerCount m z (cycleBag p a) = 1 := by
  rw [count_coprime hk ha hp (hp.coprime_iff_not_dvd.mpr pm), zp, pow, ite_eq_left rfl]

theorem origin (hk : 0 < k) (hp : p.Prime) (ha : a ∈ roots k) : a ∈ cycleBag p a :=
  cycle_mem hp (letter_ne_zero hk.ne' ha) rfl

theorem spread (hk : 0 < k) (cy : Uniform k p X) (pm : ¬ p ∣ m)
    (pow : ∀ y ∈ X, (y ^ m) ^ p = 1) (zp : z ^ p = 1) :
    X.card = p * powerCount m z X := by
  induction cy with
  | nil => simp [powerCount]
  | cons q a qp _ ha eq _ ih =>
    subst q
    have h := pow a (Multiset.mem_add.mpr (.inl (origin hk qp ha)))
    rw [Multiset.card_add,card_cycleBag,powerCount_add,through hk qp pm ha h zp,
      ih (fun y hy => pow y (Multiset.mem_add.mpr (.inr hy))),mul_add,mul_one]

theorem collapse (cy : Uniform k p X) (pm : p ∣ m) (z : ℂ) : p ∣ powerCount m z X := by
  induction cy with
  | nil => simp [powerCount]
  | cons q a qp _ _ eq _ ih =>
    subst q
    rw [powerCount_add,count_full qp pm]
    split <;> simp [ih]

theorem marked_blocks (hk : 0 < k) (cy : Uniform k p X) :
    p * X.count 1 ≤ powerCount p 1 X := by
  induction cy with
  | nil => simp
  | cons q a qp _ ha eq _ ih =>
    subst q
    rw [Multiset.count_add,mul_add,powerCount_add]
    refine Nat.add_le_add ?_ ih
    by_cases mem : 1 ∈ cycleBag p a
    · have e : a ^ p = 1 := (cycle_power qp mem).symm.trans (one_pow p)
      have h := count_coprime hk ha qp (Nat.coprime_one_right p) 1
      simp [powerCount,e] at h
      rw [h,count_full qp (dvd_refl p),ite_eq_left e,mul_one]
    rw [Multiset.count_eq_zero.mpr mem,mul_zero]
    exact Nat.zero_le _

/-- A lag with only pentagons and heptagons. -/
@[expose]
def Short (k : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ S T, X = S + T ∧ Uniform k 5 S ∧ Uniform k 7 T

theorem Short.counts (h : Short k X) (n : X.card = 34 ∨ X.card = 38) :
    ∃ S T, X = S + T ∧ Uniform k 5 S ∧ Uniform k 7 T ∧
      ((X.card = 34 ∧ S.card = 20 ∧ T.card = 14) ∨
        (X.card = 38 ∧ S.card = 10 ∧ T.card = 28)) := by
  obtain ⟨S,T,rfl,s,t⟩ := h
  have := s.divides
  have := t.divides
  refine ⟨S,T,rfl,s,t,?_⟩
  rw [Multiset.card_add] at n ⊢
  omega

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

/-- The prescribed splitting at every nonidentity lag. -/
@[expose]
def ShortLags (k : ℕ) (A B : G → ℂ) : Prop :=
  ∀ t, t ≠ 1 → Short k (rowBag (correctedList A B t))

theorem marked_corrected (A B : G → ℂ) (t : G) :
    2 ≤ (rowBag (correctedList A B t)).count 1 := by
  rw [Assembly.corrected,Multiset.count_add]
  simp

end ConductorDescent.Interval.SignedEven
