module

public import ConductorDescent.SmallNorm.FibreTuple

/-!
# Locating the projected rows in the inventory list

Classify the full triangles by equality of their cubed phases.
The collapsed pentagon, if present, prescribes its own phase
rather than just a coset. Two of the inventories occur from
either kind of punctured cycle.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

open Boundary

variable {k : ℕ} {a b c : ℂ} {X : Multiset ℂ}

/-- The multiset has one of the specified descriptions by symbols. -/
@[expose]
def Fits (k : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ t H, Bases k (seed t).groups H ∧ X = (shape t).map (letter H)

private theorem positive_base (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k) :
    Fits k (1 ::ₘ (triple 1 + (triple a + triple b))) := by
  by_cases na : a ^ 3 = 1
  · rw [base_triple odd ha na]
    by_cases nb : b ^ 3 = 1
    · rw [base_triple odd hb nb]
      exact ⟨0, _, basis1 odd, (interpret_three 1 1 1 0 0 0).symm⟩
    exact ⟨1, _, basis2 odd hb nb, (interpret_three b 1 1 0 0 1).symm⟩
  by_cases nb : b ^ 3 = 1
  · rw [base_triple odd hb nb, add_comm (triple a)]
    exact ⟨1, _, basis2 odd ha na, (interpret_three a 1 1 0 0 1).symm⟩
  by_cases ab : a ^ 3 = b ^ 3
  · rw [same_triple odd hb ha ab.symm]
    exact ⟨2, _, basis2 odd ha na, (interpret_three a 1 1 0 1 1).symm⟩
  exact ⟨3, _, basis3 odd ha hb na nb ab, (interpret_three a b 1 0 1 2).symm⟩

private theorem positive_double (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (na : a ^ 3 ≠ 1) (nb : b ^ 3 ≠ 1) :
    Fits k (1 ::ₘ (triple a + (triple a + triple b))) := by
  by_cases ab : a ^ 3 = b ^ 3
  · rw [same_triple odd hb ha ab.symm]
    exact ⟨4, _, basis2 odd ha na, (interpret_three a 1 1 1 1 1).symm⟩
  exact ⟨5, _, basis3 odd ha hb na nb ab, (interpret_three a b 1 1 1 2).symm⟩

private theorem positive (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (hc : c ∈ roots k) : Fits k (1 ::ₘ (triple a + (triple b + triple c))) := by
  by_cases na : a ^ 3 = 1
  · rw [base_triple odd ha na]
    exact positive_base odd hb hc
  by_cases nb : b ^ 3 = 1
  · rw [base_triple odd hb nb, add_left_comm]
    exact positive_base odd ha hc
  by_cases nc : c ^ 3 = 1
  · rw [base_triple odd hc nc, add_comm (triple b), add_left_comm]
    exact positive_base odd ha hb
  by_cases ab : a ^ 3 = b ^ 3
  · rw [same_triple odd hb ha ab.symm]
    exact positive_double odd ha hc na nc
  by_cases ac : a ^ 3 = c ^ 3
  · rw [same_triple odd hc ha ac.symm, add_comm (triple b)]
    exact positive_double odd ha hb na nb
  by_cases bc : b ^ 3 = c ^ 3
  · rw [same_triple odd hc hb bc.symm, add_comm (triple a), add_assoc]
    exact positive_double odd hb ha nb na
  exact ⟨6, _, basis4 odd ha hb hc na nb nc ab ac bc, (interpret_three a b c 1 2 3).symm⟩

private theorem fifth_base (odd : Odd k) (ha : a ∈ roots k) :
    Fits k (Multiset.replicate 4 1 + (triple 1 + triple a)) := by
  by_cases na : a ^ 3 = 1
  · rw [base_triple odd ha na]
    refine ⟨7, _, basis1 odd, ?_⟩
    rw [← small_one]
    exact (interpret_two 1 1 1 0 0).symm
  refine ⟨10, _, basis2 odd ha na, ?_⟩
  rw [← small_two]
  exact (interpret_two a 1 1 0 1).symm

private theorem fifth (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k) :
    Fits k (Multiset.replicate 4 1 + (triple a + triple b)) := by
  by_cases na : a ^ 3 = 1
  · rw [base_triple odd ha na]
    exact fifth_base odd hb
  by_cases nb : b ^ 3 = 1
  · rw [base_triple odd hb nb, add_comm (triple a)]
    exact fifth_base odd ha
  by_cases ab : a ^ 3 = b ^ 3
  · rw [same_triple odd hb ha ab.symm]
    exact ⟨16, _, basis2 odd ha na, (interpret_two a 1 1 1 1).symm⟩
  exact ⟨17, _, basis3 odd ha hb na nb ab, (interpret_two a b 1 1 2).symm⟩

private theorem one_slot (t : Fin 18) (a b c : ℂ) (i r : ℕ)
    (bs : Bases k (seed t).groups (reps a b c)) (form : shape t = oneBag i r) :
    Fits k (root 3 ::ₘ root 3 ^ 2 ::ₘ
      (triple (reps a b c i) + Multiset.replicate 5 (letter (reps a b c) r))) := by
  refine ⟨t, _, bs, ?_⟩
  rw [form, interpret_one]

private theorem third (odd : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k) :
    Fits k (root 3 ::ₘ root 3 ^ 2 ::ₘ (triple a + Multiset.replicate 5 b)) := by
  by_cases nb : b ^ 3 = 1
  · obtain ⟨j, hj, eq⟩ := prim.eq_pow_of_pow_eq_one nb
    rw [← eq]
    have val (x : ℂ) : root 3 ^ j = letter (reps x 1 1) j := by
      rw [letter, show j / 3 = 0 by omega, Nat.mod_eq_of_lt hj]
      exact (one_mul _).symm
    have which : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    by_cases na : a ^ 3 = 1
    · rw [base_triple odd ha na, val 1]
      rcases which with rfl | rfl | rfl
      · exact one_slot 7 1 1 1 0 0 (basis1 odd) rfl
      · exact one_slot 8 1 1 1 0 1 (basis1 odd) rfl
      exact one_slot 9 1 1 1 0 2 (basis1 odd) rfl
    rw [val a]
    rcases which with rfl | rfl | rfl
    · exact one_slot 10 a 1 1 1 0 (basis2 odd ha na) rfl
    · exact one_slot 11 a 1 1 1 1 (basis2 odd ha na) rfl
    exact one_slot 12 a 1 1 1 2 (basis2 odd ha na) rfl
  have val (x : ℂ) : b = letter (reps b x 1) 3 := by simp [letter, reps]
  by_cases na : a ^ 3 = 1
  · rw [base_triple odd ha na, val 1]
    exact one_slot 13 b 1 1 0 3 (basis2 odd hb nb) rfl
  by_cases ba : b ^ 3 = a ^ 3
  · rw [same_triple odd ha hb ba.symm]
    simpa [letter, reps] using one_slot 14 b 1 1 1 3 (basis2 odd hb nb) rfl
  rw [val a]
  exact one_slot 15 b a 1 2 3 (basis3 odd hb ha nb na ba) rfl

theorem fits (odd : Odd k) (p : Inventory k X) : Fits k X := by
  cases p with
  | positive a b c ha hb hc eq => rw [eq]; exact positive odd ha hb hc
  | third a b ha hb eq => rw [eq]; exact third odd ha hb
  | fifth a b ha hb eq => rw [eq]; exact fifth odd ha hb

end ConductorDescent.SmallNorm.Time.Ten.Fibre
