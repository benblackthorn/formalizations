module

public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Bound the fixed dimension for nonzero gains by the orbit count and prove equality when
every gain equals one. -/

public section
noncomputable section
namespace LegendrePairs.Order25.WeightedOrbit

/-- Directed reachability along the actual successor, including the empty path. -/
inductive Forward {I : Type*} (next : I → I) (start : I) : I → Prop where
  | here : Forward next start start
  | step {i : I} : Forward next start i → Forward next start (next i)

/-- A physical representative and label for every orbit, with forward coverage.
No weighted consistency condition is required. -/
structure Representatives {I : Type*} (next : I → I) (J : Type*) where
  /-- A label for each site that stays constant on every forward step. -/
  label : I → J
  /-- The chosen site for each label from which all sites with that label are reachable. -/
  point : J → I
  label_point : ∀ j, label (point j) = j
  label_step : ∀ i, label (next i) = label i
  reach : ∀ i, Forward next (point (label i)) i

/-- Functions satisfying the actual directed weighted equations. -/
@[expose] def Solutions {K I : Type*} [Field K]
    (next : I → I) (gain : I → K) : Submodule K (I → K) where
  carrier := {x | ∀ i, x i = gain i * x (next i)}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    change ∀ j, x j = gain j * x (next j) at hx
    change ∀ j, y j = gain j * y (next j) at hy
    change x i + y i = gain i * (x (next i) + y (next i))
    rw [hx i, hy i, mul_add]
  smul_mem' := by
    intro a x hx i
    change ∀ j, x j = gain j * x (next j) at hx
    change a * x i = gain i * (a * x (next i))
    rw [hx i, ← mul_assoc, mul_comm a (gain i), mul_assoc]

private theorem same_along {K I : Type*} [Field K]
    {next : I → I} {gain : I → K} (hg : ∀ i, gain i ≠ 0)
    (x y : Solutions next gain) {start finish : I} (route : Forward next start finish)
    (atStart : x.val start = y.val start) : x.val finish = y.val finish := by
  have hX : ∀ i, x.val i = gain i * x.val (next i) := x.property
  have hY : ∀ i, y.val i = gain i * y.val (next i) := y.property
  induction route with
  | here => exact atStart
  | @step i _ hi =>
      exact mul_left_cancel₀ (hg i) ((hX i).symm.trans (hi.trans (hY i)))

/-- Read a weighted solution at the original physical representatives. -/
def read {K I J : Type*} [Field K] {next : I → I}
    (r : Representatives next J) (gain : I → K) :
    Solutions next gain →ₗ[K] (J → K) where
  toFun x j := x.val (r.point j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective {K I J : Type*} [Field K] {next : I → I}
    (r : Representatives next J) {gain : I → K} (hg : ∀ i, gain i ≠ 0) :
    Function.Injective (read r gain) := by
  intro x y e
  apply Subtype.ext
  funext i
  exact same_along hg x y (r.reach i) (congrFun e (r.label i))

/-- Arbitrary nonzero gains leave at most one coordinate per actual orbit. -/
theorem finrank_le_representatives {K I J : Type*} [Field K] [Fintype J]
    {next : I → I} (r : Representatives next J) {gain : I → K}
    (hg : ∀ i, gain i ≠ 0) :
    Module.finrank K (Solutions next gain) ≤ Fintype.card J := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := read r gain) (read_injective r hg)
  simpa only [Module.finrank_fintype_fun_eq_card] using h

/-- At gain one every orbit can be filled with its independent scalar. -/
def oneEquiv {K I J : Type*} [Field K] {next : I → I}
    (r : Representatives next J) : Solutions next (fun _ => (1 : K)) ≃ₗ[K] (J → K) where
  toLinearMap := read r (fun _ => 1)
  invFun f := ⟨fun i => f (r.label i), by
    intro i
    change f (r.label i) = 1 * f (r.label (next i))
    rw [r.label_step, one_mul]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change x.val (r.point (r.label i)) = x.val i
    have hx (j : I) : x.val j = x.val (next j) := by
      have h : x.val j = 1 * x.val (next j) := x.property j
      simpa only [one_mul] using h
    have e (j : I) (route : Forward next (r.point (r.label i)) j) :
        x.val (r.point (r.label i)) = x.val j := by
      induction route with
      | here => rfl
      | @step p _ hp => exact hp.trans (hx p)
    exact e i (r.reach i)
  right_inv f := by
    funext j
    change f (r.label (r.point j)) = f j
    rw [r.label_point]

theorem finrank_one_eq_representatives {K I J : Type*} [Field K] [Fintype J]
    {next : I → I} (r : Representatives next J) :
    Module.finrank K (Solutions next (fun _ => (1 : K))) = Fintype.card J := by
  exact (oneEquiv (K := K) r).finrank_eq.trans (Module.finrank_fintype_fun_eq_card K)

end LegendrePairs.Order25.WeightedOrbit
end
