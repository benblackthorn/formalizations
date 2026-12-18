module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.Support.Nineteen.ColumnRanks
import ConductorDescent.SmallNorm.SevenProfiles

/-!
# Four joint bit values in every triple of directed columns
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset

private abbrev Direction := Bool × Fin 7

private def both_values (b : Bool) (i j : Direction) : Prop :=
  ∀ x y : Bool, ∃ d, directedColumn b i d = (if x then 1 else 0) ∧
    directedColumn b j d = (if y then 1 else 0)

private theorem separating_pair :
    ∀ b i j k, i ≠ j → i ≠ k → j ≠ k →
      both_values b i j ∨ both_values b i k ∨ both_values b j k := by
  unfold both_values
  decide +kernel

private theorem columns_differ :
    ∀ b i j, (∀ d, directedColumn b i d = directedColumn b j d) → i = j := by
  decide +kernel

private theorem all_bits {b : Bool} {i j : Direction} (h : both_values b i j) :
    ∀ x y : ℤ, Bit x → Bit y →
      ∃ d, directedColumn b i d = x ∧ directedColumn b j d = y := by
  rintro x y (rfl | rfl) (rfl | rfl)
  · exact h false false
  · exact h false true
  · exact h true false
  exact h true true

private theorem rank_directed : ∀ b, IndependentTriples (directedColumn b) := by
  have four : IndependentTriples (directedColumn true) := by
    apply columns (by decide)
    exact fun _ _ _ ij ik _ _ _ _ =>
      SmallNorm.detect_directed (by simp [Time,CyclicTime]) ij ik
  intro b
  cases b with
  | true => exact four
  | false =>
    have flip : ∀ i d, directedColumn true i d = 1 - directedColumn false i d := by
      decide +kernel
    intro S hs v u eq
    apply four S hs v ((∑ i ∈ S, v i) - u)
    intro d
    simp only [flip,Int.cast_sub,Int.cast_one,mul_sub,mul_one,sum_sub_distrib,eq]

end Order19

/-- The fourteen directed columns are distinct. Every triple has two columns
taking all four joint bit values. Every triple is independent modulo constants. -/
theorem directed_independence_at_nineteen :
  (∀ a b c : ZMod 19, (∀ x y, Bit x → Bit y → Bit (a * x + b * y + c)) →
    (a = 0 ∧ b = 0 ∧ Bit c) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
    (a = -1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 1)) ∧
  ∀ b, Function.Injective (directedColumn b) ∧
    (∀ S : Finset (Bool × Fin 7), S.card = 3 → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ∀ x y : ℤ, Bit x → Bit y → ∃ d, directedColumn b i d = x ∧ directedColumn b j d = y) ∧
    IndependentTriples (directedColumn b) := by
  constructor
  · have test : ∀ a b c : ZMod 19,
        Bit c → Bit (a + c) → Bit (b + c) → Bit (a + b + c) →
        (a = 0 ∧ b = 0 ∧ Bit c) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
        (a = -1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
        (a = 0 ∧ b = -1 ∧ c = 1) := by
      unfold Bit
      decide +kernel
    intro a b c h
    apply test
    · simpa using h 0 0 (.inl rfl) (.inl rfl)
    · simpa using h 1 0 (.inr rfl) (.inl rfl)
    · simpa using h 0 1 (.inl rfl) (.inr rfl)
    simpa using h 1 1 (.inr rfl) (.inr rfl)
  intro b
  refine ⟨fun i j h => columns_differ b i j (congrFun h),?_,rank_directed b⟩
  intro S hs
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp hs
  rcases separating_pair b i j k ij ik jk with a | a | a
  · exact ⟨i,by simp,j,by simp,ij,all_bits a⟩
  · exact ⟨i,by simp,k,by simp,ik,all_bits a⟩
  exact ⟨j,by simp,k,by simp,jk,all_bits a⟩

theorem directed_independence_at_nineteen_statement : DirectedIndependenceAtNineteen :=
  directed_independence_at_nineteen

end ConductorDescent.Statements
