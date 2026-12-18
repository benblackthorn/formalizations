module

import ConductorDescent.Basic.LabelSets
public import ConductorDescent.SmallNorm.TernaryBlocks

/-!
# Bounded symbol lists

There are three free phases in the first family and at most two
in each of the others. The index ranges allow unused coset labels.
This avoids case distinctions about which of the free phases
lie in cosets already occupied.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Finset

universe u

variable {G : Type u} [Fintype G] {A : G → ℂ} {X : Multiset ℂ} {H : ℕ → ℂ} {k : ℕ}

/-- The six forms of lists, with one bounded index per free phase. -/
inductive Inventory where
  | triangles (i : Fin 6) (j : Fin 11) (l : Fin 16)
  | pentagons (i : Fin 4) (j : Fin 7)
  | exceptional (i : Fin 6)
  | fifth (i : Fin 16)
  | seventh (i : Fin 4)
  | mixed (i : Fin 6) (j : Fin 31)

/-- Entry labels before choosing origins in the exterior cosets. -/
@[expose]
def Inventory.symbols : Inventory → List ℕ
  | .triangles i j l => [1, 2] ++ (triangle i ++ (triangle j ++ triangle l))
  | .pentagons i j => 0 :: (five i ++ five j)
  | .exceptional i => [4, 7, 10, 13] ++ ([5, 8, 11, 14] ++ triangle i)
  | .fifth i => [3, 6, 9, 12] ++ List.replicate 7 i.val
  | .seventh i => List.replicate 6 0 ++ five i
  | .mixed i j => 0 :: (triangle i ++ List.replicate 7 j.val)

private theorem base_three (base : H 0 = 1) : Fits H [1, 2] (puncture 3 1) := by
  constructor
  · intro x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [show x / 15 = 0 by omega, first_zero]
  apply (Multiset.cons_inj_right (a := (1 : ℂ))).mp
  rw [recover_puncture (by decide), cycleBag, rowBag,
    show (univ : Finset (Fin 3)).val = 0 ::ₘ 1 ::ₘ {2} by decide]
  simp [symbol, base]
  rfl

private theorem base_five (base : H 0 = 1) :
    Fits H [3, 6, 9, 12] (puncture 5 1) := by
  constructor
  · intro x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [show x / 15 = 0 by omega, first_zero]
  apply (Multiset.cons_inj_right (a := (1 : ℂ))).mp
  rw [recover_puncture (by decide), cycleBag, rowBag,
    show (univ : Finset (Fin 5)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ {4} by decide]
  simp [symbol, base]
  rfl

private theorem base_exception (base : H 0 = 1) :
    Fits H [4, 7, 10, 13] (puncture 5 (root 3)) ∧
    Fits H [5, 8, 11, 14] (puncture 5 (root 3 ^ 2)) := by
  constructor
  · constructor
    · intro x mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rw [show x / 15 = 0 by omega, first_zero]
    apply (Multiset.cons_inj_right (a := root 3)).mp
    rw [recover_puncture (by decide), cycleBag, rowBag,
      show (univ : Finset (Fin 5)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ {4} by decide]
    simp [symbol, base, mul_comm]
    rfl
  constructor
  · intro x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [show x / 15 = 0 by omega, first_zero]
  apply (Multiset.cons_inj_right (a := root 3 ^ 2)).mp
  rw [recover_puncture (by decide), cycleBag, rowBag,
    show (univ : Finset (Fin 5)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ {4} by decide]
  simp [symbol, base, mul_comm]
  rfl

private theorem phases_ne {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ i, reps a b c i ≠ 0 := by
  intro i
  unfold reps
  split_ifs <;> first | assumption | exact one_ne_zero

theorem Projected.inventory (h : Projected k X) (hk : k ≠ 0) :
    ∃ v : Inventory, ∃ H, Fits H v.symbols X := by
  cases h with
  | triangles ha hb hc eq =>
    have nz := phases_ne (letter_ne_zero hk ha) (letter_ne_zero hk hb) (letter_ne_zero hk hc)
    obtain ⟨i, hi⟩ := triangle_position nz 1
    obtain ⟨j, hj⟩ := triangle_position nz 2
    obtain ⟨l, hl⟩ := triangle_position nz 3
    rw [eq]
    exact ⟨.triangles i j l, _, (base_three rfl).append (hi.append (hj.append hl))⟩
  | fifth ha eq =>
    have nz := phases_ne (letter_ne_zero hk ha) one_ne_zero one_ne_zero
    obtain ⟨i, hi⟩ := point_position nz 1
    rw [eq]
    exact ⟨.fifth i, _, (base_five rfl).append hi⟩
  | seventh ha eq =>
    have nz := phases_ne (letter_ne_zero hk ha) one_ne_zero one_ne_zero
    obtain ⟨i, hi⟩ := five_position nz 1
    rw [eq]
    exact ⟨.seventh i, _, (Fits.ones rfl 6).append hi⟩
  | mixed ha hb eq =>
    have nz := phases_ne (letter_ne_zero hk ha) (letter_ne_zero hk hb) one_ne_zero
    obtain ⟨i, hi⟩ := triangle_position nz 1
    obtain ⟨j, hj⟩ := point_position nz 2
    rw [eq]
    exact ⟨.mixed i j, _, (hi.append hj).cons rfl⟩
  | pentagons ha hb eq =>
    have nz := phases_ne (letter_ne_zero hk ha) (letter_ne_zero hk hb) one_ne_zero
    obtain ⟨i, hi⟩ := five_position nz 1
    obtain ⟨j, hj⟩ := five_position nz 2
    rw [eq]
    exact ⟨.pentagons i j, _, (hi.append hj).cons rfl⟩
  | exceptional ha eq =>
    have nz := phases_ne (letter_ne_zero hk ha) one_ne_zero one_ne_zero
    obtain ⟨i, hi⟩ := triangle_position nz 1
    rw [eq]
    exact ⟨.exceptional i, _, (base_exception rfl).1.append ((base_exception rfl).2.append hi)⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
