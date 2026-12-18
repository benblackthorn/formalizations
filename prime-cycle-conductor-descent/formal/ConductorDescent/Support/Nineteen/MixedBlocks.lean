module

public import ConductorDescent.Statements.NineteenSplittings
public import ConductorDescent.Interval.NineteenSites
import ConductorDescent.Interval.NineteenPentagons
import ConductorDescent.Interval.Realization
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Cycles.Counts
import ConductorDescent.ShortSums.Bags
import Mathlib.Algebra.BigOperators.Fin

/-!
# Recovering the two blocks and identifying a base cycle at every nonidentity lag
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Boundary
open Interval.Nineteen (Pair Pentagons Division)
open Interval.Strict (Double Adjusted)

variable {k q s : ℕ} {A B : Row}

private theorem completion (row : IsRow k A) : IsRow k (completedRow A) := by
  rintro (_ | x)
  · exact one_pow k
  exact row x

theorem J.packed (h : J A) (pair : Pair k A B) : Pentagons k A := by
  obtain ⟨c,letters,e⟩ := ShortSums.bags_of_cycles (by decide) (completion pair.row) h
  have dv : 5 ∣ k := pair.least.symm ▸ Nat.minFac_dvd _
  rw [Fin.sum_univ_four,add_assoc,add_assoc] at e
  constructor
  · rw [Interval.Assembly.completed] at e
    have sum := congrArg Multiset.sum e
    simp only [Multiset.sum_cons,Multiset.sum_add,cycle_sum Nat.prime_five,add_zero] at sum
    exact eq_neg_of_add_eq_zero_right sum
  rw [e]
  have last : Interval.Time.Packing k (cycleBag 5 (c 3)) [5] := by
    simpa only [add_zero] using Interval.Time.Packing.cons Nat.prime_five dv
      (letters 3) Interval.Time.Packing.nil
  exact .cons Nat.prime_five dv (letters 0) (.cons Nat.prime_five dv (letters 1)
    (.cons Nat.prime_five dv (letters 2) last))

private theorem double_from (pair : Pair k A B) (shape : Interval.Nineteen.Mixed q s)
    {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
    (eq : rowBag (completedRow A) = cycleBag q a + cycleBag s b ∨
      rowBag A = {1} + (cycleBag q a + cycleBag s b)) : Double k q s A := by
  have p : q.Prime ∧ s.Prime ∧ 5 ≤ q ∧ q ≤ s := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  let X := cycleBag q a + cycleBag s b
  have both : AllLetters k X ∧ Adjusted A X := by
    have zero : X.sum = 0 := by
      rw [show X = _ from rfl,Multiset.sum_add,cycle_sum p.1,cycle_sum p.2.1,add_zero]
    rcases eq with e | e
    · change rowBag (completedRow A) = X at e
      refine ⟨e ▸ letters_rowBag _ (completion pair.row),.inl ⟨?_,e.symm⟩⟩
      rw [Interval.Assembly.completed] at e
      have h := congrArg Multiset.sum e
      rw [Multiset.sum_cons,zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have d : X ≤ rowBag A := e.symm ▸ le_add_self
    refine ⟨fun z hz => letters_rowBag _ pair.row _ (Multiset.mem_of_le d hz),.inr ⟨?_,e⟩⟩
    change (rowBag A).sum = 1
    rw [e,Multiset.sum_add,Multiset.sum_singleton,zero,add_zero]
  have qd := cycle_divides p.1 ha (fun _ hz => both.1 _ (Multiset.mem_add.mpr (.inl hz)))
  have sd := cycle_divides p.2.1 hb (fun _ hz => both.1 _ (Multiset.mem_add.mpr (.inr hz)))
  exact ⟨p.1,p.2.1,pair.least.symm.trans_le p.2.2.1,p.2.2.2,
    X,both.2,qd,sd,a,ha,b,hb,rfl⟩

theorem Mixed.divide (h : Mixed k q s A) (pair : Pair k A B) : Nonempty (Division k q s A) := by
  obtain ⟨a,ha,b,hb,cases⟩ := h
  have shape : Interval.Nineteen.Mixed q s := by
    unfold Interval.Nineteen.Mixed
    tauto
  apply pair.divide shape
  apply double_from pair shape ha hb
  rcases cases with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩
  · exact .inl e
  · exact .inr (e.trans (add_assoc _ _ _))
  exact .inr (e.trans (add_assoc _ _ _))

end Order19

/-- If a row of a Legendre pair is mixed, every prime splitting at a nonzero
lag contains a cycle of its larger prime through one. -/
theorem long_base_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → ∀ t : Time, t ≠ 1 →
      ∀ L, Decomposes k (rowBag (correctedList A B t)) L →
        ∃ c ∈ L, c.1 = s ∧ Base c := by
  intro k ho least A B h q s mixed t _ L split
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  obtain ⟨p⟩ := mixed.divide pair
  have low := p.lower pair split.packing
  rw [List.length_map] at low
  exact split.hits_one pair.hk p.form.right (p.long_mem pair split.packing) low

theorem long_base_at_nineteen_statement : LongBaseAtNineteen :=
  long_base_at_nineteen

/-- In a Legendre pair a mixed row excludes all four companion types.
If both row sums are signs then both rows have type J. -/
theorem mixed_exclusion_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    (∀ q s, Mixed k q s A → RowType k B → False) ∧
    (Signed A → Signed B → J A ∧ J B) := by
  intro k ho least A B h
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  constructor
  · intro q s mixed other
    obtain ⟨p⟩ := mixed.divide pair
    rcases other with j | ⟨r,u,x⟩
    · exact Interval.Nineteen.one_mixed pair p (j.packed pair.swap)
    obtain ⟨y⟩ := x.divide pair.swap
    exact Interval.Nineteen.two_mixed pair p y
  intro a b
  obtain ⟨x,y⟩ := Interval.Nineteen.signed pair a b
  exact ⟨x.split pair.hk size_time,y.split pair.hk size_time⟩

theorem mixed_exclusion_at_nineteen_statement : MixedExclusionAtNineteen :=
  mixed_exclusion_at_nineteen

end ConductorDescent.Statements
