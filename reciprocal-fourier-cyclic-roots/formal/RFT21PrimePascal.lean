module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

/- Over any field, k distinct exponent residues make the first k
   binomial rows injective. No factorial division, including k=p. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open scoped BigOperators Classical

variable {K : Type} [Field K] {k : ℕ}

private theorem step (a i : ℕ) :
    (a : K) * (a.choose i : K) =
    (i : K) * (a.choose i : K) + ((i : K)+1) * (a.choose (i+1) : K) := by
  have r : (a+1) * a.choose i = (a.choose i + a.choose (i+1)) * (i+1) := by
    rw [Nat.add_one_mul_choose_eq,Nat.choose_succ_succ]
  have t : ((a : K)+1) * (a.choose i : K) =
      ((a.choose i : K) + (a.choose (i+1) : K)) * ((i : K)+1) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      congrArg (fun m : ℕ => (m : K)) r
  calc
    _ = ((a : K)+1) * (a.choose i : K) - (a.choose i : K) := by ring
    _ = _ := by rw [t]; ring

private theorem isolate (a : Fin k → ℕ)
    (distinct : Function.Injective (fun j => (a j : K))) (j : Fin k)
    (s : Finset (Fin k)) (out : j ∉ s) (v : Fin k → K)
    (supp : ∀ l, l ≠ j → l ∉ s → v l = 0)
    (mom : ∀ i : ℕ, i ≤ s.card → (∑ l, ((a l).choose i : K) * v l) = 0) :
    v j = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have m := mom 0 (Nat.zero_le _)
    rw [Finset.sum_eq_single j] at m
    · simpa using m
    · intro l _ h
      rw [supp l h (by simp),mul_zero]
    · simp
  | @insert l s hl ih =>
    have jl : j ≠ l := fun e => out (Finset.mem_insert.mpr (Or.inl e))
    have js : j ∉ s := fun h => out (Finset.mem_insert.mpr (Or.inr h))
    let w (t : Fin k) := ((a t : K) - (a l : K)) * v t
    have ws : ∀ t, t ≠ j → t ∉ s → w t = 0 := by
      intro t ht hn
      by_cases h : t = l
      · subst t; simp [w]
      · have t0 := supp t ht (by simp [h,hn])
        simp [w,t0]
    have wm : ∀ i : ℕ, i ≤ s.card → (∑ t, ((a t).choose i : K) * w t) = 0 := by
      intro i hi
      have h₀ := mom i
        (by rw [Finset.card_insert_of_notMem hl]; exact Nat.le_trans hi (Nat.le_succ _))
      have h₁ := mom (i+1) (by rw [Finset.card_insert_of_notMem hl]; exact Nat.succ_le_succ hi)
      calc
        _ = ((i : K) - (a l : K)) * (∑ t, ((a t).choose i : K) * v t) +
            ((i : K)+1) * (∑ t, ((a t).choose (i+1) : K) * v t) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro t _
          unfold w
          calc
            _ = ((a t : K) * ((a t).choose i : K) -
                (a l : K) * ((a t).choose i : K)) * v t := by ring
            _ = _ := by rw [step]; ring
        _ = 0 := by rw [h₀,h₁]; ring
    have r : ((a j : K) - (a l : K)) * v j = 0 := ih js w ws wm
    exact (mul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr (fun h => jl (distinct h)))

theorem pascal (a : Fin k → ℕ) (distinct : Function.Injective (fun j => (a j : K)))
    (M : Matrix (Fin k) (Fin k) K)
    (entry : ∀ i j, M i j = ((a j).choose i.val : K)) : M.det ≠ 0 := by
  have inj : Function.Injective M.mulVec := by
    intro v w h
    apply sub_eq_zero.mp
    funext j
    let s := (Finset.univ : Finset (Fin k)).erase j
    have out : j ∉ s := by simp [s]
    have add : insert j s = Finset.univ := by simp [s]
    have card : s.card + 1 = k := by
      have t := Finset.card_insert_of_notMem out
      rw [add,Finset.card_univ,Fintype.card_fin] at t
      exact t.symm
    change (v-w) j = 0
    apply isolate a distinct j s out (v-w)
    · intro t ht hn
      exact False.elim (hn (by simp [s,ht]))
    · intro i hi
      let r : Fin k := ⟨i,by linarith only [hi,card]⟩
      have e : (∑ t, M r t * v t) = ∑ t, M r t * w t := congrFun h r
      simp only [entry] at e
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr e
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
