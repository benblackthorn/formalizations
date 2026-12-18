module

public import ConductorDescent.Interval.SevenDirections
import ConductorDescent.Boundary.Splitting

/-!
# Locating the two marked positions

If neither full triangle has cube label one, precisely two letters
have cube one. Their values are the two distinct primitive cube roots.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

open scoped Classical

universe w

variable {G : Type w} [Fintype G]
variable {k : ℕ} {A : G → ℂ} {a b : ℂ}

/-- The cube labels, including the two marked sites when separated. -/
@[expose]
def MarkedLabels (A : G → ℂ) (a b : ℂ) : Prop :=
  (∀ x, A x ^ 3 = 1 ∨ A x ^ 3 = a ∨ A x ^ 3 = b) ∧
    (a ≠ 1 → b ≠ 1 → ∃ u v, u ≠ v ∧ A u ^ 3 = 1 ∧ A v ^ 3 = 1 ∧ A u ≠ A v ∧
      ∀ x, A x ^ 3 = 1 → x = u ∨ x = v)

private theorem locate
    (eq : rowBag A = root 3 ::ₘ (root 3 ^ 2) ::ₘ (cycleBag 3 a + cycleBag 3 b)) :
    MarkedLabels A (a ^ 3) (b ^ 3) := by
  have h := root_primitive 3 (by decide)
  have w := h.pow_eq_one
  have v : (root 3 ^ 2) ^ 3 = 1 := by rw [pow_right_comm, w, one_pow]
  constructor
  · intro x
    have hit : A x ∈ rowBag A := Multiset.mem_map_of_mem _ (mem_univ_val x)
    rw [eq, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_add] at hit
    rcases hit with e | e | l | r
    · exact .inl ((congrArg (· ^ 3) e).trans w)
    · exact .inl ((congrArg (· ^ 3) e).trans v)
    · exact .inr (.inl (cycle_power (by decide) l))
    · exact .inr (.inr (cycle_power (by decide) r))
  intro ha hb
  have one : root 3 ∈ rowBag A := by simp [eq]
  have two : root 3 ^ 2 ∈ rowBag A := by simp [eq]
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp one
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp two
  have ne : A x ≠ A y := fun e => (by decide : (1 : ℕ) ≠ 2)
    (h.pow_inj (by decide : 1 < 3) (by decide : 2 < 3)
      ((pow_one _).trans (hx.symm.trans (e.trans hy))))
  have xy : x ≠ y := fun e => ne (congrArg A e)
  have xc : A x ^ 3 = 1 := by rw [hx, w]
  have yc : A y ^ 3 = 1 := by rw [hy, v]
  let T := univ.filter fun z => (1 : ℂ) = A z ^ 3
  have count : T.card = 2 := by
    have empty : ((cycleBag 3 a + cycleBag 3 b).map (· ^ 3)).count 1 = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hit
      obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp hit
      exact (Multiset.mem_add.mp hz).elim
        (fun l => ha ((cycle_power (by decide) l).symm.trans he))
        (fun r => hb ((cycle_power (by decide) r).symm.trans he))
    have c : ((rowBag A).map (· ^ 3)).count 1 = T.card := by
      rw [rowBag, Multiset.map_map, Multiset.count_map]
      rfl
    rw [← c, eq, Multiset.map_cons, Multiset.map_cons, w, v, Multiset.count_cons_self,
      Multiset.count_cons_self, empty]
  have all : {x, y} = T := eq_of_subset_of_card_le (by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact mem_filter.mpr ⟨mem_univ _, xc.symm⟩
    · exact mem_filter.mpr ⟨mem_univ _, by rw [mem_singleton.mp h, yc]⟩)
    (by rw [count]; simp [xy])
  refine ⟨x, y, xy, xc, yc, ne, fun z hz => ?_⟩
  have hit : z ∈ T := mem_filter.mpr ⟨mem_univ z, hz.symm⟩
  simpa only [← all, mem_insert, mem_singleton] using hit

theorem two_labels (ko : Odd k) (dv : 3 ∣ k) (n : Fintype.card G = 8)
    (row : IsRow k A) (total : rowSum A = -1) :
    ∃ a b : ℂ, a ∈ roots k ∧ b ∈ roots k ∧ MarkedLabels A a b := by
  obtain ⟨a, b, eq⟩ := inventory ko dv n row total
  have l : a ∈ rowBag A := by simp [eq, triangle]
  have r : b ∈ rowBag A := by simp [eq, triangle]
  exact ⟨_, _, letter_pow (letters_rowBag _ row _ l),
    letter_pow (letters_rowBag _ row _ r), locate eq⟩

end ConductorDescent.Interval.Triangles
