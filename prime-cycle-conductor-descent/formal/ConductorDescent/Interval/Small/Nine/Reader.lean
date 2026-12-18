module

public import ConductorDescent.Interval.Small.Nine.Trace
public import ConductorDescent.Interval.Small.Nine.Matrix
import ConductorDescent.Interval.Small.Nine.Coefficient

/-!
# Taking a dot product without carries
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

theorem expand (f : ℕ → ℕ) : nine f = ∑ i : Fin 9, f i.val := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  rfl

theorem Window.uniform {n : ℕ} (f g : Fin n → ℕ) (w : ℕ)
    (h : ∀ i, Window (f i) (g i) w) :
    Window (∑ i, f i) (∑ i, g i) (n * w) := by
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    Window.sum univ f g (fun _ => w) h

theorem Window.entry (f : ℕ → ℕ) {a b : ℕ} (ha : a < 9) (hb : b < 9) :
    Window (matrix f * edge a b) (amount (f a) (f b)) (9 * (9 * 2^31)) := by
  let i : Fin 9 := ⟨a, ha⟩
  let j : Fin 9 := ⟨b, hb⟩
  have cell (s t : Fin 9) :
      Window ((amount (f s.val) (f t.val) <<< (58 * (9*s.val+t.val))) * edge a b)
        (if s = i then if t = j then amount (f a) (f b) else 0 else 0) (2^31) := by
    rw [edge, shift_eq, shift_eq, one_mul]
    have e : 9*s.val+t.val = 9*a+b ↔ s = i ∧ t = j := by
      simp only [Fin.ext_iff, i, j]
      omega
    have h := Window.select (i := 9*s.val+t.val) (j := 9*a+b) (by omega)
      (amount_lt (f s.val) (f t.val))
    simp only [e] at h
    by_cases hi : s = i
    · by_cases hj : t = j
      · subst s t
        simpa only [and_self, ↓reduceIte] using h
      simpa only [hi, hj, and_false, ↓reduceIte] using h
    simpa only [hi, false_and, ↓reduceIte] using h
  have h := Window.uniform _ _ _ fun s => Window.uniform _ _ _ (cell s)
  simp only [sum_ite_irrel, sum_ite_eq', mem_univ, ↓reduceIte, sum_const_zero] at h
  simp only [matrix, expand, sum_mul]
  exact h

end ConductorDescent.Interval.Small.NineSites
