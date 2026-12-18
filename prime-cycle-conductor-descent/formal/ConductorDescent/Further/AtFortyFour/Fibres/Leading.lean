module

public import ConductorDescent.Further.AtFortyFour.Masks.Nonzero
import ConductorDescent.Further.AtFortyFour.Edge

/-!
# A nontrivial kernel at the first nonzero coefficient

The other end of an edge contributes only its zeroth coefficient.
For the two moving colours this is a single eleventh root per
occupied fibre. The zeroth coefficients of all three colours add
to zero.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}
    {H : Higher 3 n G} {f : Chart k G} {w : Frequency}

/-- Zeroth coefficients at the reflected frequency for the mask of colour `a`. -/
@[expose]
noncomputable def weights (w : Frequency) (H : Higher 3 n G) (f : Chart k G)
    (a : Bool) : I → E := opposite w H f (colour a) 0

private theorem opposite_total (w : Frequency) (H : Higher 3 n G)
    (f : Chart k G) (c : I) :
    opposite w H f 0 0 c = -weights w H f true c - weights w H f false c := by
  have h : ∑ b, opposite w H f b 0 c = 0 := by
    unfold opposite transform
    simp only [pascal, Nat.choose_zero_right, Nat.cast_one, apply_ite embed,
      map_one, map_zero, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq, w.reflect.sum_zero]
  have all : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [all, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (by rw [neg_add, sub_eq_add_neg]; rfl)

theorem weights_empty {a : Bool} {c : I} (e : f.masks H a c = 0) :
    weights w H f a c = 0 := by
  simp [weights, opposite, transform, cell_empty e]

theorem weights_value {a : Bool} {c : I} {j : J} (hw : w.Kills)
    (h : f.masks H a c = translate j) : weights w H f a c = w.wave (-j) :=
  opposite_value h hw

/-- A nonzero solution of the packet equations. Each moving component
vanishes on fibres where its mask is empty. -/
structure Kernel (k : Bool) (m : Masks) (x y z a b : I → E) : Prop where
  live : ∃ c, x c ≠ 0 ∨ y c ≠ 0 ∨ z c ≠ 0
  left : ∀ c, m true c = 0 → x c = 0
  right : ∀ c, m false c = 0 → y c = 0
  first : ∀ d, ∑ c, (z c * b (plus k c d) +
    (x c * (-a (plus k c d) - b (plus k c d)) + y c * a (plus k c d))) = 0
  second : ∀ d, ∑ c, (z c * a (plus k c d) +
    (x c * b (plus k c d) + y c * (-a (plus k c d) - b (plus k c d)))) = 0

private theorem first_equations {r : ℕ} (hr : r ≤ 3^(n+1))
    (low : ∀ i < r, ∀ b c, cell w H f b i c = 0) (s : ZMod 3) (hs : s ≠ 0)
    (d : I) :
    ∑ c, ∑ b, cell w H f b r c * opposite w H f (b-s) 0 (plus k c d) = 0 := by
  have large : 0 < 3^(n+1) := by positivity
  refine Eq.trans ?_ (cell_equations H f w s hs d (r := r) (by omega))
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  symm
  rw [sum_eq_single_of_mem (r,0) (mem_antidiagonal.mpr (by simp))]
  intro uv hu ne
  have h := mem_antidiagonal.mp hu
  have less : uv.1 < r := by
    by_contra! z
    exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [low uv.1 less, zero_mul]

theorem has_kernel (cl : Classified (f.masks H)) (hw : w.Kills) :
    ∃ x y z, Kernel k (f.masks H) x y z (weights w H f true) (weights w H f false) := by
  classical
  let prop (r : ℕ) := r ≤ 3^(n+1) ∧ ∃ b c, cell w H f b r c ≠ 0
  have ex : ∃ r, prop r := some_cell cl hw
  let r := Nat.find ex
  obtain ⟨hr, b, c, nz⟩ := Nat.find_spec ex
  have low (i) (hi : i < r) (v j) : cell w H f v i j = 0 :=
    by_contra fun bad => Nat.find_min ex hi ⟨hi.le.trans hr, v, j, bad⟩
  have all : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  refine ⟨cell w H f 1 r, cell w H f 2 r, cell w H f 0 r,
    ⟨⟨c, ?_⟩, fun t e => zero_cell (a := true) e r,
      fun t e => zero_cell (a := false) e r, ?_, ?_⟩⟩
  · rcases (by decide : ∀ a : ZMod 3, a = 1 ∨ a = 2 ∨ a = 0) b with h | h | h
    · exact Or.inl (h ▸ nz)
    · exact Or.inr (Or.inl (h ▸ nz))
    exact Or.inr (Or.inr (h ▸ nz))
  · intro d
    have h := first_equations hr low 1 (by decide) d
    simp only [all, sum_insert (by decide : (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3))),
      sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      sum_singleton, sub_self, opposite_total] at h
    exact h
  intro d
  have h := first_equations hr low 2 (by decide) d
  simp only [all, sum_insert (by decide : (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3))),
    sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
    sum_singleton, sub_self, opposite_total] at h
  exact h

end ConductorDescent.FortyFour
