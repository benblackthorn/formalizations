module

public import PESteps
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section
noncomputable section

/-! # Optimal allocations and two-coordinate transfers -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

open Finset

variable {J : ℕ} {lam : ℝ} {z : Fin J → ℝ}

/-- The unnormalized optimization over allocations. -/
@[expose] def Best (d : ℝ → ℝ) (lam : ℝ) (z : Fin J → ℝ) : Prop :=
  Feasible lam z ∧ ∀ w : Fin J → ℝ, Feasible lam w → (∑ i, d (w i)) ≤ ∑ i, d (z i)

/-- Zero deficit at zero. -/
theorem loss_zero : loss 0 = 0 := by
  rw [at_floor le_rfl, zero_mul]

/-- Nonnegative deficit. -/
theorem loss_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ loss x := by
  rw [at_floor h]
  exact mul_nonneg h (mass_nonneg h _)

/-- The ordered increment estimate in metric form. -/
theorem dist_loss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (loss x) (loss y) ≤ dist x y := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (ordered hy h).1), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (ordered hy h).2
  rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (ordered hx h).1),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact (ordered hx h).2

/-- Continuity at all means, including the common boundaries of the pieces. -/
theorem continuous_loss : ContinuousOn loss (Set.Ici 0) := by
  suffices LipschitzOnWith 1 loss (Set.Ici 0) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  exact fun _ hx _ hy => by simpa using dist_loss hx hy

private theorem compact_alloc (J : ℕ) (a : ℝ) :
    IsCompact {z : Fin J → ℝ | Feasible a z} := by
  let b := (J:ℝ) * a
  have he : {u : Fin J → ℝ | Feasible a u} =
      {u | ∀ i, u i ∈ Set.Icc (0:ℝ) b} ∩ {u | (∑ i, u i) = b} := by
    ext u
    exact ⟨fun h => ⟨fun i => ⟨h.1 i, by
      change u i ≤ J * a
      rw [← h.2]
      exact single_le_sum (fun k _ => h.1 k) (mem_univ i)⟩, h.2⟩,
      fun h => ⟨fun i => (h.1 i).1, h.2⟩⟩
  rw [he]
  exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

/-- Equal allocation is always available at a nonnegative mean. -/
theorem equal_alloc (J : ℕ) (hl : 0 ≤ lam) : Feasible lam (fun _ : Fin J => lam) :=
  ⟨fun _ => hl, by simp⟩

/-- Attainment for any continuous reward, including the cutoff majorant. -/
theorem exists_best {d : ℝ → ℝ} (hd : ContinuousOn d (Set.Ici 0))
    (J : ℕ) (hl : 0 ≤ lam) : ∃ z : Fin J → ℝ, Best d lam z := by
  let S := {v : Fin J → ℝ | Feasible lam v}
  have h : ContinuousOn (fun v => ∑ i, d (v i)) S := by
    apply continuousOn_finsetSum
    intro i _
    exact hd.comp (continuous_apply i).continuousOn (fun v hv => hv.1 i)
  obtain ⟨v,hv,hmax⟩ := (compact_alloc J lam).exists_isMaxOn ⟨_, equal_alloc J hl⟩ h
  exact ⟨v, hv, fun _ hw => hmax hw⟩

/-- The raw maximum and the normalized definition agree. -/
theorem optimum_iff (hJ : 0 < J) (hl : 0 < lam) : Optimum lam z ↔ Best loss lam z := by
  have compare (u v : Fin J → ℝ) :
      objective lam u ≤ objective lam v ↔ (∑ i, loss (u i)) ≤ ∑ i, loss (v i) :=
    div_le_div_iff_of_pos_right (by positivity)
  have best_val {v : Fin J → ℝ} (h : Best loss lam v) : objective lam v = psi J lam := by
    apply Eq.symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨v, h.1, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (compare u v).2 (h.2 u hu)
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_best continuous_loss J hl.le
    refine ⟨h.1, fun w hw => (compare w z).1 ?_⟩
    rw [h.2, ← best_val hv]
    exact (compare w v).2 (hv.2 w hw)
  exact fun h => ⟨h.1, best_val h⟩

/-- An allocation maximizing the original reward exists. -/
theorem exists_optimum (hJ : 0 < J) (hl : 0 < lam) :
    ∃ z : Fin J → ℝ, Optimum lam z := by
  obtain ⟨z, hz⟩ := exists_best continuous_loss J hl.le
  exact ⟨z, (optimum_iff hJ hl).2 hz⟩

/-- The optimum bounds every allocation. -/
theorem le_psi (hJ : 0 < J) (hl : 0 < lam) (h : Feasible lam z) :
    objective lam z ≤ psi J lam := by
  obtain ⟨w,hw⟩ := exists_optimum hJ hl
  rw [← hw.2]
  exact div_le_div_of_nonneg_right (((optimum_iff hJ hl).1 hw).2 z h) (by positivity)

/-- Moving any affordable amount from one coordinate to another cannot help. -/
theorem exchange {d : ℝ → ℝ} (h : Best d lam z) {i j : Fin J} (hne : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ z i) :
    d (z i - t) + d (z j + t) ≤ d (z i) + d (z j) := by
  let w := fun k => if k = i then z i - t else if k = j then z j + t else z k
  have delta (g : ℝ → ℝ) :
      (∑ k, g (w k)) = (∑ k, g (z k)) + (g (z i - t) - g (z i)) +
        (g (z j + t) - g (z j)) := by
    calc
      _ = ∑ k, (g (z k) + (if k = i then g (z i - t) - g (z i) else 0) +
          (if k = j then g (z j + t) - g (z j) else 0)) := by
            apply sum_congr rfl
            intro k _
            by_cases hki : k = i
            · subst k
              simp [w, hne]
            by_cases hkj : k = j
            · subst k
              simp [w, hki]
            simp [w, hki, hkj]
      _ = _ := by simp [sum_add_distrib]
  have hw : Feasible lam w := by
    constructor
    · intro k
      dsimp [w]
      split
      · exact sub_nonneg.mpr hi
      split
      · exact add_nonneg (h.1.1 _) ht
      exact h.1.1 _
    have he := delta id
    simp only [id_eq, h.1.2] at he
    linarith
  have ha := h.2 w hw
  rw [delta] at ha
  linarith

end Poisson
end PolylogExtractors

end

/-! ## A sharp square-root majorant for the Poisson deficit -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

private theorem tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    log x - log m ≤ (x-m)/m := by
  rw [← log_div hx.ne' hm.ne', sub_div, div_self hm.ne']
  exact log_le_sub_one_of_pos (by positivity)

private theorem half_step {x : ℝ} (hx : 0 < x) :
    (x+1) * log (x+1) - x * log x - 1 ≤ log (x+1/2) := by
  let m := x + 1/2
  have hm : 0 < m := by unfold m; positivity
  let f := fun t : ℝ => t * (log t - 1) - t * log m - (t-m)^2/(2*m)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (log t - log m - (t-m)/m) t := by
    have h := (((hasDerivAt_id' t).mul ((Real.hasDerivAt_log ht.ne').sub_const 1)).sub
      ((hasDerivAt_id' t).mul_const (log m))).sub
        ((((hasDerivAt_id' t).sub_const m).pow 2).div_const (2*m))
    convert h using 1
    norm_num
    field_simp
    ring
  have hf : AntitoneOn f (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(hd t ht').deriv]
    exact sub_nonpos.mpr (tangent ht' hm)
  have h := hf (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show x+1 ∈ Set.Ioi (0:ℝ) by exact add_pos hx one_pos) (le_add_of_nonneg_right zero_le_one)
  dsimp only [f] at h
  rw [show (x+1-m)^2 = (x-m)^2 by unfold m; ring] at h
  change _ ≤ log m
  linarith

/-- Logarithm of the peak value of the Poisson shortfall divided by the square root of the mean. -/
private def peak (j : ℕ) : ℝ :=
  let v := (j:ℝ) + 1/2
  (-v) + v * log v - log j.factorial

private theorem peak_le (j : ℕ) : peak j ≤ peak 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    refine le_trans ?_ ih
    simp only [peak, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [log_mul (by positivity) (by positivity), add_right_comm (j:ℝ) 1 (1/2)]
    have h := half_step (show 0 < (j:ℝ) + 1/2 by positivity)
    rw [show (j:ℝ) + 1/2 + 1/2 = j + 1 by ring] at h
    linarith

/-- At every nonnegative mean the single-atom deficit is at most its
    square root times the normalized height of the first peak. -/
theorem single_bound {x : ℝ} (hx : 0 ≤ x) :
    loss x ≤ √x / √(2 * exp 1) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, loss_zero]
  rw [← log_le_log_iff (loss_pos h) (by positivity), at_floor h.le,
    log_mul h.ne' (mass_pos h _).ne', log_mass h, log_div (by positivity) (by positivity),
    log_sqrt h.le, log_sqrt (by positivity), log_mul (by positivity) (by positivity), log_exp]
  let j := ⌊x⌋₊
  let v := (j:ℝ) + 1/2
  have hv : 0 < v := by unfold v; positivity
  have h1 := (le_div_iff₀ hv).mp (tangent h hv)
  have h2 := peak_le j
  change -v + v * log v - log j.factorial ≤ peak 0 at h2
  have h0 : peak 0 = -1/2 - log 2/2 := by
    simp only [peak, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, log_one,
      log_div one_ne_zero (show (2:ℝ) ≠ 0 by norm_num)]
    ring
  rw [h0] at h2
  dsimp only [v, j] at h1 h2
  linarith

/-- The tangent to the square root at the average. -/
theorem tangent_root {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    √x ≤ (x + a) / (2 * √a) := by
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (√x - √a), sq_sqrt hx, sq_sqrt ha.le]

/-- The upper bound after summing over all coordinates. -/
theorem psi_bound {J : ℕ} (hJ : 0 < J) {a : ℝ} (ha : 0 < a) :
    psi J a ≤ 1 / √(2 * exp 1 * a) := by
  obtain ⟨z,hz⟩ := exists_optimum hJ ha
  rw [← hz.2, objective]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (single_bound (hz.1.1 i)).trans
      (div_le_div_of_nonneg_right (tangent_root (hz.1.1 i) ha) (by positivity)))
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hz.1.2] at h
  refine le_trans (div_le_div_of_nonneg_right h (by positivity)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sqrt_mul (show 0 ≤ 2 * exp 1 by positivity) a]
  apply le_of_eq
  field_simp
  ring

end Poisson
end PolylogExtractors

end

/-! ## Invariance of the optimum under a tail replacement -/

section

open Classical

namespace PolylogExtractors

namespace Poisson

open Real

variable {J l : ℕ} {a : ℝ} {z : Fin J → ℝ}

/-- A coordinate above the mean guarantees a recipient below it. -/
theorem exists_below (h : Feasible a z) {i : Fin J} (hi : a < z i) :
    ∃ j, z j < a := by
  by_contra! he
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => he j)
    ⟨i, Finset.mem_univ _, hi⟩
  simp [h.2] at ht

/-- A coordinate below the mean likewise entails one above it. -/
theorem exists_above (h : Feasible a z) {i : Fin J} (hi : z i < a) :
    ∃ j, a < z j := by
  by_contra! he
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => he j)
    ⟨i, Finset.mem_univ _, hi⟩
  simp [h.2] at ht

/-- No maximizing coordinate can be more than one unit above another. -/
theorem width (h : Best loss a z) (i j : Fin J) : z i ≤ z j + 1 := by
  by_contra! hg
  have hv := h.1.1 j
  have hne : i ≠ j := by rintro rfl; linarith
  have he := exchange h hne zero_le_one (by linarith)
  have hf := falling hv (show z j < z i - 1 by linarith)
  rw [sub_add_cancel] at hf
  linarith

/-- In particular a maximizing coordinate is bounded by the mean plus one. -/
theorem near_mean (h : Best loss a z) (i : Fin J) : z i ≤ a + 1 := by
  rcases le_or_gt (z i) a with he | he
  · linarith
  obtain ⟨j,hj⟩ := exists_below h.1 he
  exact (width h i j).trans (by linarith)

end Poisson

open Poisson

end PolylogExtractors

end

/-! ## The worst score on capped laws is attained on uniform supports -/

section

open Classical

namespace PolylogExtractors

namespace Supports

open Finset

variable {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R] {n k l m : ℕ}

theorem top (f : X → ℝ) (a : k ≤ Fintype.card X) :
    ∃ s : Finset X, s.card = k ∧ ∀ x ∈ s, ∀ y ∉ s, f y ≤ f x := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨s,q,h⟩ := ih (by omega)
    have ne : (univ \ s).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset (subset_univ _),card_univ,q]
      omega
    obtain ⟨v,hv,m⟩ := exists_max_image _ f ne
    refine ⟨insert v s,by rw [card_insert_of_notMem (mem_sdiff.mp hv).2,q],?_⟩
    intro x hx y hy
    have z : y ∉ s := fun g => hy (mem_insert_of_mem g)
    rcases mem_insert.mp hx with rfl|w
    · exact m y (mem_sdiff.mpr ⟨mem_univ _,z⟩)
    exact h x w y z

theorem weighted (p : X → ℝ) (hp : Source p k) (f : X → ℝ)
    (a : 2^k ≤ Fintype.card X) :
    ∃ s : Finset X, s.card = 2^k ∧
      (∑ x, p x * f x) ≤ ∑ x, flat s x * f x := by
  obtain ⟨s,q,h⟩ := top f a
  have r : s.Nonempty := card_pos.mp (by rw [q]; positivity)
  obtain ⟨v,hv,b⟩ := exists_min_image s f r
  refine ⟨s,q,?_⟩
  have t (x) : p x * (f x - f v) ≤ flat s x * (f x - f v) := by
    by_cases g : x ∈ s
    · rw [flat,ite_eq_left g,q,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (hp.2.2 x) (sub_nonneg.mpr (b x g))
    rw [flat,ite_eq_right g,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hp.1 x) (sub_nonpos.mpr (h v hv x g))
  have t' := sum_le_sum (s := univ) fun x _ => t x
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2.1,(from_flat q.ge).2.1] at t'
  linarith only [t']

theorem select (p : X → ℝ) (hp : Source p k) (f : X → ℝ) (a : 2^k ≤ Fintype.card X) :
    ∃ g : Word k → X, Function.Injective g ∧
      (∑ x, p x * f x) ≤ avg (fun x => f (g x)) := by
  obtain ⟨s,q,h⟩ := weighted _ hp f a
  have v : Fintype.card (Word k) = Fintype.card s := by rw [TV.card,Fintype.card_coe,q]
  let e := Fintype.equivOfCardEq v
  refine ⟨fun x => (e x).val,fun _ _ d => e.injective (Subtype.ext d),h.trans_eq ?_⟩
  rw [flat_sum,avg,Equiv.sum_comp e (fun x => f x.val),v,Fintype.card_coe]
  exact congrArg (fun x : ℝ => x / s.card) (Finset.sum_attach s f).symm

theorem select2 (p : X → ℝ) (q : Y → ℝ) (hp : Source p k) (hq : Source q l)
    (a : 2^k ≤ Fintype.card X) (b : 2^l ≤ Fintype.card Y) (f : X → Y → ℝ) :
    ∃ g : Word k → X, ∃ h : Word l → Y, Function.Injective g ∧ Function.Injective h ∧
      (∑ x, ∑ y, p x * q y * f x y) ≤ avg (fun x => avg fun y => f (g x) (h y)) := by
  obtain ⟨g,i,u⟩ := select p hp (fun x => ∑ y, q y * f x y) a
  obtain ⟨h,j,v⟩ := select q hq (fun y => avg fun x => f (g x) y) b
  refine ⟨g,h,i,j,?_⟩
  simp only [mul_assoc,← mul_sum]
  apply u.trans
  rw [Avg.sum,Avg.interchange]
  simp only [Avg.cmul]
  exact v
end Supports
end PolylogExtractors

end
