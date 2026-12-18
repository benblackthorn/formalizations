module

public import ConductorDescent.Statements.NineteenSplittings
import ConductorDescent.Interval.NineteenRows
import ConductorDescent.Interval.SignedRows

/-!
# Signed rows and the four possible inventories
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Boundary
open Interval.Nineteen (Pair)

variable {k : ℕ} {A B : Row}

theorem size_time : Fintype.card Time = 19 := by simp [Time,CyclicTime]

private theorem positive_site (pair : Pair k A B) (pos : rowSum A = 1) :
    ∃ x, A x = 1 := by
  obtain ⟨X,h,_⟩ := Interval.Strict.adjusted_of_bound pair.odd pair.least (by decide)
    (by rw [pair.size]) (by rw [pair.size]; decide) pair.row (.inr pos)
  rcases h with ⟨neg,_⟩ | ⟨_,e⟩
  · rw [pos] at neg
    norm_num at neg
  have mem : (1 : ℂ) ∈ rowBag A := by rw [e]; simp
  obtain ⟨x,_,hx⟩ := Multiset.mem_map.mp mem
  exact ⟨x,hx⟩

private theorem signed_form (pair : Pair k A B) (h : Signed A) : RowType k A := by
  rcases pair.shape h with j | ⟨q,s,shape,data⟩
  · exact .inl (j.split pair.hk pair.size)
  refine .inr ⟨q,s,?_⟩
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,_,_,a,ha,b,hb,e⟩ := data.minus (by rw [pair.size])
    exact ⟨a,ha,b,hb,.inl ⟨rfl,rfl,e⟩⟩
  · obtain ⟨a,ha,b,hb,e⟩ := data.plus (by rw [pair.size])
    exact ⟨a,ha,b,hb,.inr (.inl ⟨rfl,rfl,e.trans (add_assoc _ _ _).symm⟩)⟩
  obtain ⟨a,ha,b,hb,e⟩ := data.plus (by rw [pair.size])
  exact ⟨a,ha,b,hb,.inr (.inr ⟨rfl,rfl,e.trans (add_assoc _ _ _).symm⟩)⟩

end Order19

/-- In a Legendre pair, two nonzero sums can be phased to signs. Each signed
row has one of the four types, and a row of sum one contains a one. -/
theorem signed_rows_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A ≠ 0 → rowSum B ≠ 0 →
    (∃ a ∈ roots k, ∃ b ∈ roots k, (phase a A, phase b B) ∈ legendrePairs k Time ∧
      Signed (phase a A) ∧ Signed (phase b B)) ∧
    (Signed A → (rowSum A = 1 → ∃ x, A x = 1) ∧ RowType k A) ∧
    (Signed B → (rowSum B = 1 → ∃ x, B x = 1) ∧ RowType k B) := by
  intro k ho least A B h ha hb
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  exact ⟨Interval.signed_pair ho h ha hb,fun x => ⟨positive_site pair,signed_form pair x⟩,
    fun y => ⟨positive_site pair.swap,signed_form pair.swap y⟩⟩

theorem signed_rows_at_nineteen_statement : SignedRowsAtNineteen :=
  signed_rows_at_nineteen

end ConductorDescent.Statements
