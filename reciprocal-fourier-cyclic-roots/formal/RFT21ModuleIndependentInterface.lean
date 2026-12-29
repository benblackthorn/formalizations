module

import Mathlib.Algebra.Polynomial.Div
public import RFT21ModuleFrameInterface

public section

/- No determinant is cancelled on the family. Only the one
   distinguished endpoint scalar is cancelled in this argument. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Comparison
open scoped BigOperators Classical
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
variable {I J : Type} [Fintype I] [Fintype J]

theorem bound {T : Type} [Fintype T] (u : T → ℕ) :
    ∃ n : ℕ, ∀ i, u i < n := by
  have aux (t : Finset T) : ∃ n : ℕ, ∀ i ∈ t, u i < n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨u i + n + 1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | mem
      · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      · exact lt_trans (hn j mem) (Nat.lt_succ_of_le (Nat.le_add_left _ _))
  obtain ⟨n,hn⟩ := aux Finset.univ
  exact ⟨n,fun i => hn i (Finset.mem_univ i)⟩

theorem step_degree (c : ℂ) {p : Polynomial ℂ} (ne : p ≠ 0) :
    ((X - C c) * p).natDegree = 1 + p.natDegree := by
  have hx : (X - C c : Polynomial ℂ) ≠ 0 := by
    intro h
    have e := natDegree_X_sub_C c
    rw [h,natDegree_zero] at e
    exact (Nat.succ_ne_zero _) e.symm
  have top := mul_ne_zero (leadingCoeff_ne_zero.mpr hx) (leadingCoeff_ne_zero.mpr ne)
  rw [natDegree_mul' top,natDegree_X_sub_C]

variable {s : A} {c : ℂ} {v : I → B}

theorem Frame.roots (frame : Frame s c v) (p : I → Polynomial ℂ)
    (h : (∑ i, action s B (p i) * v i) = 0) : ∀ i, IsRoot (p i) c := by
  have hr := congrArg (read s c B) h
  simp only [map_sum,map_mul,read_action,map_zero] at hr
  have evals : ∀ i, aeval c (p i) = 0 := by
    apply frame.independent (fun i => aeval c (p i))
    simpa only [Algebra.smul_def] using hr
  intro i
  exact evals i

theorem Frame.free (frame : Frame s c v)
    (cancel : Function.Injective (fun x : B => algebraMap A B (gap s c) * x))
    (p : I → Polynomial ℂ) (h : (∑ i, action s B (p i) * v i) = 0) :
    ∀ i, p i = 0 := by
  have scalar : action s B (X - C c) = algebraMap A B (gap s c) := by
    change aeval (via A B s) (X - C c) = via A B (s - algebraMap ℂ A c)
    rw [map_sub,map_sub,aeval_X,aeval_C,(via A B).commutes]
  have go (n : ℕ) : ∀ q : I → Polynomial ℂ,
      (∀ i, q i ≠ 0 → (q i).natDegree < n) →
      (∑ i, action s B (q i) * v i) = 0 → ∀ i, q i = 0 := by
    induction n with
    | zero =>
      intro q b _ i
      by_contra ne
      exact Nat.not_lt_zero _ (b i ne)
    | succ n ih =>
      intro q b eq
      have parts (i : I) : ∃ r, q i = (X-C c) * r :=
        dvd_iff_isRoot.mpr (frame.roots q eq i)
      let r := fun i => Classical.choose (parts i)
      have e (i) : q i = (X-C c) * r i := Classical.choose_spec (parts i)
      have small (i) (ne : r i ≠ 0) : (r i).natDegree < n := by
        have nz : q i ≠ 0 := by
          intro bad
          have a := step_degree c ne
          rw [← e,bad,natDegree_zero,Nat.add_comm 1] at a
          exact (Nat.succ_ne_zero _) a.symm
        have a := b i nz
        rw [e,step_degree c ne,Nat.add_comm 1] at a
        exact Nat.lt_of_succ_lt_succ a
      have zero : (∑ i, action s B (r i) * v i) = 0 := by
        apply cancel
        change algebraMap A B (gap s c) * (∑ i, action s B (r i) * v i) =
          algebraMap A B (gap s c) * 0
        rw [mul_zero,Finset.mul_sum,← scalar]
        simpa only [e,map_mul,mul_assoc] using eq
      intro i
      rw [e,ih r small zero i,mul_zero]
  obtain ⟨n,hn⟩ := bound (fun i => (p i).natDegree)
  exact go n p (fun i _ => hn i) h

end Comparison
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
