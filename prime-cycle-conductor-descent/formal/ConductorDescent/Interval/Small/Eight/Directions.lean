module

public import ConductorDescent.Interval.Small.Eight.Profile

/-!
# Lifting the signed counts to the three directed edges
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {v : Fin 8 → Bool × Bool} {L : Fin 8 → ℂ} {D : Fin 3 → ℂ}
open Triangles (edges)


theorem flat_test (row : IsRow 3 L) (ne : z ^ 3 ≠ 1) (w : Fin 3 → ZMod 3) :
    test v L (probe z w) = 0 := by
  have miss (i j : Fin 8) : (L i / L j) ^ 3 ≠ z ^ 3 := by
    rw [div_pow,show L i ^ 3 = 1 from row i,show L j ^ 3 = 1 from row j,div_one]
    exact ne.symm
  simp only [test,off_phase (miss _ _),mul_zero,sum_const_zero]

namespace Profile

theorem count (h : Profile k v L D) (nz : z ≠ 0) (ne : z ^ 3 ≠ 1) :
    test v L (probe z 1) = (edges D (z ^ 3)).card := by
  rcases h with ⟨rfl,row⟩ | ⟨sp,eq,_⟩
  · rw [flat_test row ne,count_edges]
    simp [ne.symm]
  exact sp.count eq nz

theorem lift (h : Profile k v L D) (hk : k ≠ 0) (i : Fin 3) : ∃ x ≠ (0 : ℂ), x ^ 3 = D i := by
  have nz := letter_ne_zero hk (h.labels.1 i)
  rcases h with ⟨rfl,_⟩ | ⟨_,eq,_⟩
  · exact ⟨1,one_ne_zero,one_pow _⟩
  obtain ⟨j,e⟩ := (by decide : ∀ u : Fin 3, ∃ i : Fin 8, part i = u) i
  have d := (eq j).trans (congrArg D e)
  exact ⟨L j,fun w => nz (by rw [← d,w]; norm_num),d⟩

theorem source (h : Profile k v L D) (hk : k ≠ 0) (some : 0 < (edges D z).card) :
    ∃ x ≠ (0 : ℂ), x ^ 3 = z := by
  obtain ⟨⟨i,j⟩,e⟩ := card_pos.mp some
  obtain ⟨a,na,u⟩ := h.lift hk i
  obtain ⟨b,nb,w⟩ := h.lift hk j
  exact ⟨a/b,div_ne_zero na nb,by rw [div_pow,u,w]; exact (mem_filter.mp e).2⟩

end Profile

theorem tripled (n : ℕ) (pos : 0 < n) (zero : (n : ZMod 3) = 0) : 3 ≤ n := by
  by_contra! small
  interval_cases n <;> revert zero <;> decide

end ConductorDescent.Interval.Small.EightSites
