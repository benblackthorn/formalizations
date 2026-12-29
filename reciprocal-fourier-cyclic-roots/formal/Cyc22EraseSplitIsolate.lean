module

public import Cyc22EraseSplitProjection

public section

/- A new key is kept in the kernel of a prescribed output sample.
   Prime uncertainty forces the coefficient at that new key nonzero. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ}

/-- Linear Fourier sampling from one set of residue positions to another. -/
@[expose] def samples (q : ℂ) (R Z : Finset Key) : (↥R → ℂ) →ₗ[ℂ] (↥Z → ℂ) where
  toFun a j := ∑ t : ↥R, ((q^12)^j.val.val)^t.val.val * a t
  map_add' a b := by
    funext j
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    change (∑ t : ↥R, ((q^12)^j.val.val)^t.val.val * (c * a t)) =
      c * ∑ t : ↥R, ((q^12)^j.val.val)^t.val.val * a t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _

theorem room (q : ℂ) (R Z : Finset Key) (lt : Z.card < R.card) :
    ∃ a : ↥R → ℂ, a ≠ 0 ∧ samples q R Z a = 0 := by
  let g := samples q R Z
  by_contra none
  have bot : LinearMap.ker g = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro a ha
    change a = 0
    by_contra nz
    exact none ⟨a,nz,ha⟩
  have step := g.finrank_range_add_finrank_ker
  have hbot : Module.finrank ℂ (LinearMap.ker g) = 0 := by rw [bot]; simp
  have cap := (LinearMap.range g).finrank_le
  rw [hbot,add_zero,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at step
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at cap
  linarith only [step,cap,lt]

theorem new_key (hq : IsPrimitiveRoot q 22)
    (S Z : Finset Key) (size : Z.card ≤ S.card) (i : Key) (out : i ∉ S) :
    ∃ f : Key → ℂ, f i ≠ 0 ∧ (∀ t, t ∉ S → t ≠ i → f t = 0) ∧
      ∀ j ∈ Z, shortWave q f j = 0 := by
  obtain ⟨R,sub,eqn⟩ := Finset.exists_subset_card_eq size
  have miss : i ∉ R := fun h => out (sub h)
  let T := insert i R
  have lt : Z.card < T.card := by
    rw [show T = insert i R from rfl,Finset.card_insert_of_notMem miss,eqn]
    exact Nat.lt_succ_self _
  obtain ⟨a,nz,zero⟩ := room q T Z lt
  let f (t : Key) : ℂ := if h : t ∈ T then a ⟨t,h⟩ else 0
  have off (t : Key) (h : t ∉ T) : f t = 0 := by simp only [f,dite_eq_right h]
  have eq (t : ↥T) : f t.val = a t := by simp only [f,dite_eq_left t.property]
  have row (j : Key) (hj : j ∈ Z) : shortWave q f j = 0 := by
    have e := on_keys T (fun t => ((q^12)^j.val)^t.val * f t)
      (fun t h => by rw [off t h,mul_zero])
    change (∑ t : ↥T, ((q^12)^j.val)^t.val.val * f t.val) = shortWave q f j at e
    rw [← e]
    simp only [eq]
    exact congrFun zero ⟨j,hj⟩
  have ni : f i ≠ 0 := by
    intro bad
    have support (t : Key) (h : t ∉ R) : f t = 0 := by
      by_cases same : t = i
      · subst t; exact bad
      · exact off t (fun p => h ((Finset.mem_insert.mp p).resolve_left same))
    have kill := key_zero hq R Z f support row eqn.le
    apply nz
    funext t
    exact (eq t).symm.trans (congrFun kill t.val)
  refine ⟨f,ni,?_,row⟩
  intro t ht ne
  exact off t (fun m => ht (sub ((Finset.mem_insert.mp m).resolve_left ne)))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
