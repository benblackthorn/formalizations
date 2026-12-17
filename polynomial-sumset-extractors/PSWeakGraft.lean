module

public import PSApproxData
import PSProgramsProofsBasic
import Mathlib.Data.Fin.Tuple.Sort

/-! Reading an affine word with one shared continuation for each key. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

open Relation

private abbrev GraftVertex (p : ℕ) {R : Type} (m : R → ℕ) :=
  (Σ i : Fin p, V i.val) ⊕ (Σ c, Fin (m c))

variable {n p K : ℕ} {R : Type} {m : R → ℕ}

private theorem graft_size [Finite R] (p : ℕ) (bound : ∀ c, m c ≤ K) :
    Nat.card (GraftVertex p m) ≤ 2 ^ p - 1 + Nat.card R * K := by
  let := Fintype.ofFinite R
  have count : (∑ i : Fin p, 2 ^ i.val : ℕ) + 1 = 2 ^ p := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  unfold GraftVertex V F
  simp only [Nat.card_sum, Nat.card_sigma, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  apply Nat.add_le_add
  · omega
  · simpa [Nat.card_eq_fintype_card] using
      Finset.sum_le_sum (s := Finset.univ) (fun c _ => bound c)

private def level : GraftVertex p m → ℕ
  | .inl u => u.1.val
  | .inr ⟨_, v⟩ => p + v.val

private def inCopy (c : R) : Fin (m c) ⊕ F → GraftVertex p m ⊕ F :=
  Sum.map (fun v => .inr ⟨c, v⟩) id

variable (X : V n →ᵃ[F] V p) (key : V p → R) (Q : ∀ c, Program n (m c))

private def atWord {j : ℕ} (w : V j) : GraftVertex p m ⊕ F :=
  if h : j < p then .inl (.inl ⟨⟨j, h⟩, w⟩)
  else
    let c := key (w ∘ Fin.castLE (le_of_not_gt h))
    inCopy c (Q c).root

private def graftQuery : GraftVertex p m → V n →ₗ[F] F
  | .inl u => (LinearMap.proj u.1).comp X.linear
  | .inr ⟨c, v⟩ => (Q c).query v

private def graftBranch : GraftVertex p m → F → GraftVertex p m ⊕ F
  | .inl u, a => atWord key Q (Fin.snoc u.2 (a + X 0 u.1))
  | .inr ⟨c, v⟩, a => inCopy c ((Q c).branch v a)

private def graftEdge (u v : GraftVertex p m) : Prop :=
  ∃ a, graftBranch X key Q u a = .inl v

private def live : GraftVertex p m → Prop
  | .inl _ => True
  | .inr ⟨c, v⟩ => (Q c).Reachable v

private theorem atWord_internal {j : ℕ} (w : V j) (hj : j ≤ p) {v : GraftVertex p m}
    (h : atWord key Q w = .inl v) : j ≤ level v ∧ live Q v := by
  unfold atWord at h
  split at h
  · cases h
    exact ⟨le_rfl, trivial⟩
  · rename_i hlen
    let c := key (w ∘ Fin.castLE (le_of_not_gt hlen))
    change inCopy c (Q c).root = .inl v at h
    cases hr : (Q c).root with
    | inl r =>
      rw [hr] at h
      cases h
      exact ⟨hj.trans (Nat.le_add_right _ _), r, hr, .refl⟩
    | inr b => rw [hr] at h; contradiction

private theorem copy_edge {c : R} {i : Fin (m c)} {v : GraftVertex p m}
    (h : graftEdge X key Q (.inr ⟨c, i⟩) v) :
    ∃ j, v = .inr ⟨c, j⟩ ∧ (Q c).Edge i j := by
  obtain ⟨a, ha⟩ := h
  rw [graftBranch] at ha
  cases hb : (Q c).branch i a with
  | inl j =>
    rw [hb] at ha
    exact ⟨j, (Sum.inl.inj ha).symm, a, hb⟩
  | inr b => rw [hb] at ha; contradiction

private theorem edge_progress {u v : GraftVertex p m} (h : graftEdge X key Q u v) :
    level u < level v ∧ (live Q u → live Q v) := by
  rcases u with u | ⟨c, i⟩
  · obtain ⟨a, ha⟩ := h
    rw [graftBranch] at ha
    have next := atWord_internal key Q _ u.1.isLt ha
    exact ⟨next.1, fun _ => next.2⟩
  · obtain ⟨j, rfl, edge⟩ := copy_edge X key Q h
    exact ⟨Nat.add_lt_add_left edge.lt _, fun hi => Program.Reachable.next hi edge⟩

private theorem path_progress {u v : GraftVertex p m}
    (path : ReflTransGen (graftEdge X key Q) u v) :
    (u = v ∨ level u < level v) ∧ (live Q u → live Q v) := by
  induction path with
  | refl => exact ⟨Or.inl rfl, id⟩
  | tail _ edge ih =>
    obtain ⟨hlt, next⟩ := edge_progress X key Q edge
    exact ⟨Or.inr ((ih.1.elim (fun h => le_of_eq (congrArg level h)) LT.lt.le).trans_lt hlt),
      next ∘ ih.2⟩

/-- After a path enters a continuation, all its later vertices lie in the same copy. -/
private theorem copy_path {c : R} {i : Fin (m c)} {v : GraftVertex p m}
    (path : ReflTransGen (graftEdge X key Q) (.inr ⟨c, i⟩) v) :
    ∃ j, v = .inr ⟨c, j⟩ ∧ ReflTransGen (Q c).Edge i j := by
  induction path with
  | refl => exact ⟨i, rfl, .refl⟩
  | tail _ edge ih =>
    obtain ⟨k, rfl, hk⟩ := ih
    obtain ⟨j, rfl, hj⟩ := copy_edge X key Q edge
    exact ⟨j, rfl, hk.tail hj⟩

/-- A prefix query has a lifted coordinate witness. A continuation witness vanishes on
the entire prefix, including the queries from other paths arriving at the same key. -/
private theorem graft_witness (U : Submodule F (V n))
    (lift : ∀ x, ∃ z ∈ U, X.linear z = x)
    (weak : ∀ c, (Q c).WeakOn (U ⊓ LinearMap.ker X.linear))
    (v : GraftVertex p m) (hv : live Q v) :
    ∃ z ∈ U, graftQuery X Q v z ≠ 0 ∧ ∀ u, live Q u →
      ReflTransGen (graftEdge X key Q) u v → u ≠ v → graftQuery X Q u z = 0 := by
  rcases v with v | ⟨c, i⟩
  · obtain ⟨z, hz, hcoord⟩ := lift (Pi.single v.1 1)
    refine ⟨z, hz, ?_, ?_⟩
    · change X.linear z v.1 ≠ 0
      rw [hcoord, Pi.single_eq_same]
      exact one_ne_zero
    · intro u _ path ne
      have earlier := (path_progress X key Q path).1.resolve_left ne
      rcases u with u | ⟨d, j⟩
      · change X.linear z u.1 = 0
        rw [hcoord, Pi.single_eq_of_ne (show u.1 < v.1 from earlier).ne]
      · exact False.elim ((Nat.le_add_right p j.val).not_gt (earlier.trans v.1.isLt))
  · obtain ⟨z, ⟨hz, hker⟩, hnonzero, hprior⟩ := weak c i hv
    refine ⟨z, hz, hnonzero, ?_⟩
    rintro (u | ⟨d, j⟩) hu path ne
    · exact congrFun (LinearMap.mem_ker.mp hker) u.1
    · obtain ⟨k, heq, inside⟩ := copy_path X key Q path
      cases heq
      exact hprior j ⟨hu, inside⟩ (fun h => ne (by rw [h]))

/-- Evaluating a prefix adds the affine constants to the branch labels. At full length
the selected copy evaluates the original input, even if its root is already a sink. -/
private theorem graft_output (z : V n) (out : GraftVertex p m ⊕ F → F)
    (sink : ∀ b, out (.inr b) = b)
    (step : ∀ v, out (.inl v) = out (graftBranch X key Q v (graftQuery X Q v z))) :
    out (atWord key Q (0 : V 0)) = (Q (key (X z))).run z := by
  have bit (i : Fin p) : X.linear z i + X 0 i = X z i :=
    (congrFun (congrFun X.decomp z) i).symm
  have read (j : ℕ) (hj : j ≤ p) :
      out (atWord key Q (0 : V 0)) = out (atWord key Q (X z ∘ Fin.castLE hj)) := by
    induction j with
    | zero => rw [Subsingleton.elim (0 : V 0) (X z ∘ Fin.castLE hj)]
    | succ j ih =>
      have h : j < p := hj
      rw [ih h.le, atWord, dite_eq_left h, step, graftBranch, graftQuery,
        LinearMap.comp_apply, LinearMap.proj_apply, bit]
      exact congrArg (fun w => out (atWord key Q w)) (Fin.snoc_init_self (X z ∘ Fin.castLE hj))
  have copy_run (c : R) : out (inCopy c (Q c).root) = (Q c).run z := by
    have follow (j : ℕ) :
        out (inCopy c (Q c).root) = out (inCopy c (((Q c).step z)^[j] (Q c).root)) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        cases ((Q c).step z)^[j] (Q c).root with
        | inl i => exact step (.inr ⟨c, i⟩)
        | inr b => rfl
    rw [follow (m c), (Q c).iterate_runFrom]
    exact sink ((Q c).run z)
  rw [read p le_rfl, atWord, dite_eq_right (lt_irrefl p)]
  exact copy_run (key (X z))

/-- An affine word can select shared weak programs whose available directions fix that
word. Sharing costs one copy per key and one vertex per proper prefix. -/
theorem weak_prefix_graft : WeakPrefixGraft := by
  intro n p K R _ U X lift key m Q hQ
  let k := Nat.card (GraftVertex p m)
  let e₀ := (Finite.equivFin (GraftVertex p m)).symm
  let e := (Tuple.sort (level ∘ e₀)).trans e₀
  have sorted : Monotone (level ∘ e) := Tuple.monotone_sort (level ∘ e₀)
  let label : GraftVertex p m ⊕ F → Fin k ⊕ F := Sum.map e.symm id
  have internal {w : GraftVertex p m ⊕ F} {i : Fin k} (h : label w = .inl i) :
      w = .inl (e i) := by
    cases w with
    | inl u => exact congrArg Sum.inl (e.symm_apply_eq.mp (Sum.inl.inj h))
    | inr b => contradiction
  have edge {u v : Fin k} {a : F} (h : label (graftBranch X key Q (e u) a) = .inl v) :
      graftEdge X key Q (e u) (e v) := ⟨a, internal h⟩
  let P : Program n k :=
    { root := label (atWord key Q (0 : V 0))
      query := fun u => graftQuery X Q (e u)
      branch := fun u a => label (graftBranch X key Q (e u) a)
      forward := fun _ _ _ h => sorted.reflect_lt (edge_progress X key Q (edge h)).1 }
  refine ⟨k, P, ?_, ?_, graft_size p (fun c => (hQ c).2)⟩
  · have path {u v : Fin k} (h : ReflTransGen P.Edge u v) :
        ReflTransGen (graftEdge X key Q) (e u) (e v) := by
      apply ReflTransGen.lift (p := graftEdge X key Q) e _ u v h
      rintro i j ⟨a, ha⟩
      exact edge ha
    have reachable {u : Fin k} (hu : P.Reachable u) : live Q (e u) := by
      obtain ⟨r, hr, hru⟩ := hu
      apply (path_progress X key Q (path hru)).2
      exact (atWord_internal key Q (0 : V 0) (Nat.zero_le p) (internal hr)).2
    intro v hv
    obtain ⟨z, hz, fresh, prior⟩ :=
      graft_witness X key Q U lift (fun c => (hQ c).1) (e v) (reachable hv)
    exact ⟨z, hz, fresh, fun u hu ne => prior (e u) (reachable hu.1) (path hu.2)
      (e.injective.ne ne)⟩
  · intro z
    apply graft_output X key Q z (P.runFrom z ∘ label) (P.runFrom_inr z)
    intro v
    change P.runFrom z (.inl (e.symm v)) =
      P.runFrom z (label (graftBranch X key Q v (graftQuery X Q v z)))
    rw [P.runFrom_inl]
    change P.runFrom z (label (graftBranch X key Q (e (e.symm v))
      (graftQuery X Q (e (e.symm v)) z))) = _
    rw [e.apply_symm_apply]

end PolynomialSums
