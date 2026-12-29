module

public import Cyc22EraseSplitPlane

public section

/- Integer relation generated at the true same-q alternant, after
   any unknown common complex factor has been cancelled. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

variable {q : ℂ} {k : ℕ}

/-- Alternating sum of characters on the six assignments. -/
@[expose] def alternant (q : ℂ) (p : Frame) (j : F) := alt p j (chi q)
/-- Character-weighted sum of the alternants at the selected frequencies. -/
@[expose] def test (q : ℂ) (p : Frame) (P : Finset F) (h y : F) :=
  ∑ j ∈ P, chi q (-((j-h)*y)) * alternant q p j

theorem code_term (hq : IsPrimitiveRoot q 22) (p : Frame) (h y j : F) :
    Code q k (chi q (-((j-h)*y)) * alternant q p j)
      (alt p j (fun t => (t + -((j-h)*y))^k)) := by
  let r := -((j-h)*y)
  have atom (t : F) : Code q k (chi q r * chi q t) ((t+r)^k) := by
    have u := code_finite (q := q) (k := k) (fun _ : Unit => (1:ℤ)) (fun _ => t+r)
    simpa [chi_add hq,mul_comm] using u
  unfold alternant alt
  simp only [mul_sub]
  exact (((atom _).sub (atom _)).sub ((atom _).sub (atom _))).sub ((atom _).sub (atom _))

theorem code_test (hq : IsPrimitiveRoot q 22) (p : Frame) (P : Finset F) (h y : F) :
    Code q k (test q p P h y) (order p P h k y) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [test],by simp [order]⟩
  | @insert j P hj ih =>
    obtain ⟨u,a,b⟩ := code_term (k := k) hq p h y j
    obtain ⟨v,c,d⟩ := ih
    refine ⟨fun i => u i+v i,?_,?_⟩
    · simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,a,c]
      unfold test
      rw [Finset.sum_insert hj]
    · simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,b,d]
      unfold order
      rw [Finset.sum_insert hj]

theorem no_flat {Y P : Finset F} (hq : IsPrimitiveRoot q 22) (p : Frame)
    (h : F) (size : Y.card = 4) (card : P.card = 4) (hm : h ≠ p.m) (hn : h ≠ p.n)
    (away : ∀ j ∈ P, j ≠ h ∧ j ≠ p.m ∧ j ≠ p.n)
    (flat : ∀ y ∈ Y, ∀ z ∈ Y, test q p P h y = test q p P h z) :
    False := by
  have eqn (k : ℕ) (lo : 4 ≤ k) (hi : k ≤ 6) :
      ∀ y ∈ Y, ∀ z ∈ Y, order p P h k y = order p P h k z := by
    intro y hy z hz
    exact code_nine (code_test hq p P h y) (code_test hq p P h z)
      hq (by linarith only [lo]) (by linarith only [hi]) (flat y hy z hz)
  obtain ⟨r1,r2,r3⟩ := necessary size p h eqn
  exact centered card hm hn p.mn away r1 r2 r3

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
