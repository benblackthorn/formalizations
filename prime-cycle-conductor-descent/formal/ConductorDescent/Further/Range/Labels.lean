module

public import ConductorDescent.Further.Range.Alternatives

/-!
# Power labels of the full blocks

At negative sign every site belongs to a block. At positive sign
set aside one site carrying the letter one. The remaining labels
are exactly the powers seen on the other sites.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

theorem power_card (qd : q ∣ d) (cyc : Uniform k q X) :
    (powerImage d X).card * q ≤ X.card := by
  induction cyc with
  | nil => simp [powerImage]
  | @cons r a rp rd ha eq Y _ ih =>
    subst r
    have sub : powerImage d (cycleBag q a + Y) ⊆ insert (a ^ d) (powerImage d Y) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
      rcases Multiset.mem_add.mp hx with h | h
      · obtain ⟨u, rfl⟩ := qd
        exact mem_insert.mpr (.inl (by rw [pow_mul, cycle_power rp h, pow_mul]))
      exact mem_insert.mpr (.inr (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ h)))
    have cap := Nat.mul_le_mul_right q ((card_le_card sub).trans (card_insert_le _ _))
    rw [Nat.succ_mul] at cap
    rw [Multiset.card_add, card_cycleBag]
    omega

variable [Fintype G]

theorem Minus.labels (minus : Minus k q A) (qp : q.Prime) (qd : q ∣ d)
    (len : Fintype.card G + 1 = h * q) :
    ∃ S : Finset ℂ, S.card ≤ h ∧ ∀ x, A x ^ d ∈ S := by
  refine ⟨powerImage d (rowBag (completedRow A)), ?_, fun x => ?_⟩
  · have le := power_card qd minus.2
    rw [card_rowBag, Fintype.card_option, len] at le
    exact Nat.le_of_mul_le_mul_right le qp.pos
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _
    (Multiset.mem_map.mpr ⟨some x, mem_univ_val _, rfl⟩))

theorem Plus.labels (plus : Plus k q A) (qp : q.Prime) (qd : q ∣ d)
    (len : Fintype.card G = h * q + 1) :
    ∃ (S : Finset ℂ) (o : G), A o = 1 ∧ S.card ≤ h ∧
      (∀ x, x ≠ o → A x ^ d ∈ S) ∧ ∀ z ∈ S, ∃ x, x ≠ o ∧ A x ^ d = z := by
  classical
  obtain ⟨_, X, eq, cyc⟩ := plus
  have hit : (1 : ℂ) ∈ rowBag A := by rw [eq]; simp
  obtain ⟨o, _, ho⟩ := Multiset.mem_map.mp hit
  let U := univ.erase o
  have rest : U.val.map A = X := by
    have split : univ.val = o ::ₘ U.val := by
      have no : o ∉ U := notMem_erase _ _
      rw [← cons_val no, cons_eq_insert, show insert o U = univ from insert_erase (mem_univ _)]
    unfold rowBag at eq
    rw [split, Multiset.map_cons, ho, ← Multiset.singleton_add] at eq
    exact add_left_cancel eq
  refine ⟨powerImage d X, o, ho, ?_, ?_, ?_⟩
  · have card := congrArg Multiset.card eq
    rw [card_rowBag, len, Multiset.card_add, Multiset.card_singleton] at card
    exact Nat.le_of_mul_le_mul_right ((power_card qd cyc).trans (by omega)) qp.pos
  · intro x ne
    rw [← rest]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _
      (Multiset.mem_map_of_mem _ (show x ∈ U.val from mem_erase.mpr ⟨ne, mem_univ _⟩)))
  intro z hz
  rw [← rest] at hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact ⟨x, (mem_erase.mp hx).1, rfl⟩


end ConductorDescent.Further.Range
