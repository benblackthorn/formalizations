module

public import ConductorDescent.Statements.NineteenCirculants
import ConductorDescent.Support.Nineteen.EraseCycles
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.Primary
import ConductorDescent.Support.Deletion

/-!
# Primary projection on rows and corrected lists
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open ConductorDescent.Interval

variable {k : ℕ} {A B : Row}

theorem delete_corrected (k q : ℕ) (A B : Row) (t : Time) :
    correctedList (deletePrimary k q ∘ A) (deletePrimary k q ∘ B) t =
      deletePrimary k q ∘ correctedList A B t := by
  funext i
  have conj (z : ℂ) : deletePrimary k q (starRingEnd ℂ z) =
      starRingEnd ℂ (deletePrimary k q z) := delete_star _ _ _
  rcases i with (_ | _) | (_ | _) <;>
    simp [correctedList,completedRow,delete_one,delete_mul,conj]

theorem AllPentagons.primary (all : AllPentagons A B) (hk : 0 < k) (d : 5 ∣ k)
    (a : IsRow k A) (b : IsRow k B) :
    let π := primaryProjection k 5
    0 < k.factorization 5 ∧ AllPentagons (π ∘ A) (π ∘ B) ∧
    (π ∘ A, π ∘ B) ∈ normalizedPairs (5 ^ k.factorization 5) Time := by
  intro π
  obtain ⟨pos,_,_,_,im,_,_,_,_,_,preserve⟩ :=
    projection_preserves_cycles.{0} k 5 hk Nat.prime_five d
  have row {X : Row} (hx : IsRow k X) (pent : J X) : J (π ∘ X) := by
    have letters : IsRow k (completedRow X) := by
      rintro (_ | i)
      · exact one_pow _
      exact hx i
    have e : completedRow (π ∘ X) = π ∘ completedRow X := by
      funext i
      cases i
      · exact (one_pow _).symm
      rfl
    rw [J,e]
    exact preserve _ _ _ letters pent
  have projected : AllPentagons (π ∘ A) (π ∘ B) := by
    refine ⟨row a all.1,row b all.2.1,?_⟩
    intro t ne
    have e : correctedList (π ∘ A) (π ∘ B) t = π ∘ correctedList A B t := by
      funext i
      rcases i with (_ | _) | (_ | _) <;>
        simp [π,primaryProjection,correctedList,completedRow,mul_pow]
    rw [e]
    exact preserve _ _ _ (corrected_row (P := (A,B)) a b t) (all.2.2 t ne)
  refine ⟨pos,projected,⟨fun i => im _ (a i),fun i => im _ (b i),?_⟩,
    projected.1.sum,projected.2.1.sum⟩
  intro t ne
  have eq := pentagon_sum (projected.2.2 t ne)
  rw [rowSum,corrected_sum] at eq
  exact eq_neg_of_add_eq_zero_right eq

end Order19

end ConductorDescent.Statements
