module

public import PSUpper
import Mathlib.Data.Fin.Tuple.Sort

/-! A prefix decision tree with a shared suffix tree for each distinct residual function. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem coordinate_of_increasing {n s : ℕ} (P : Program n s) (i : Fin s → Fin n)
    (query : ∀ u, P.query u = LinearMap.proj (i u))
    (edge : ∀ u v, P.Edge u v → i u < i v) : P.IsCoordinate := by
  have path : ∀ {u v}, Relation.ReflTransGen P.Edge u v → i u ≤ i v := by
    intro u v h
    induction h with
    | refl => exact le_rfl
    | tail _ huv ih => exact ih.trans (edge _ _ huv).le
  refine ⟨i, query, fun u v huv => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
  exact ((path ha.2).trans_lt ((edge u v huv).trans_le (path hb))).ne heq.symm

private def readStep {α : Type} {n : ℕ} (i : α → Fin n) (branch : α → F → α ⊕ F)
    (x : V n) : α ⊕ F → α ⊕ F
  | .inl u => branch u (x (i u))
  | .inr c => .inr c

/-- Sorting the internal vertices by coordinate gives a topological order.
This change of labels preserves the output on every input. -/
private theorem program_of_order {α : Type} [Finite α] {n : ℕ} (i : α → Fin n)
    (root : α ⊕ F) (branch : α → F → α ⊕ F)
    (increasing : ∀ u a v, branch u a = .inl v → i u < i v)
    (f : V n → F) (computes : ∀ x, (readStep i branch x)^[Nat.card α] root = .inr (f x)) :
    ∃ P : Program n (Nat.card α), P.IsCoordinate ∧ P.run = f := by
  let e₀ := (Finite.equivFin α).symm
  let e := (Tuple.sort (i ∘ e₀)).trans e₀
  have sorted : Monotone (i ∘ e) := Tuple.monotone_sort (i ∘ e₀)
  let label : α ⊕ F → Fin (Nat.card α) ⊕ F := Sum.map e.symm id
  have advance : ∀ u a v, label (branch (e u) a) = .inl v → i (e u) < i (e v) := by
    intro u a v h
    cases hb : branch (e u) a with
    | inl w =>
      rw [hb] at h
      have hw : w = e v := e.symm_apply_eq.mp (Sum.inl.inj h)
      exact increasing _ _ _ (hb.trans (congrArg Sum.inl hw))
    | inr c => rw [hb] at h; contradiction
  let P : Program n (Nat.card α) :=
    { root := label root
      query := fun u => LinearMap.proj (i (e u))
      branch := fun u a => label (branch (e u) a)
      forward := fun u a v h => sorted.reflect_lt (advance u a v h) }
  refine ⟨P, coordinate_of_increasing P (i ∘ e) (fun _ => rfl) ?_, ?_⟩
  · rintro u v ⟨a, h⟩
    exact advance u a v h
  · funext x
    have step : Function.Semiconj label (readStep i branch x) (P.step x) := by
      rintro (u | c)
      · change label (branch u (x (i u))) =
          label (branch (e (e.symm u)) (x (i (e (e.symm u)))))
        rw [e.apply_symm_apply]
      · rfl
    change Sum.elim (fun _ => 0) id ((P.step x)^[Nat.card α] (label root)) = f x
    rw [← step.iterate_right _ root, computes]
    rfl

private abbrev TreeNode (m : ℕ) := Σ j : Fin m, V j.val

private theorem card_tree (m : ℕ) : Nat.card (TreeNode m) + 1 = 2 ^ m := by
  unfold TreeNode V F
  simp only [Nat.card_sigma, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private def treeAt {m j : ℕ} {β : Type} (node : TreeNode m → β) (leaf : V m → β)
    (w : V j) : β :=
  if h : j < m then node ⟨⟨j, h⟩, w⟩ else leaf (w ∘ Fin.castLE (le_of_not_gt h))

/-- Each step appends the next bit. After all `m` queries the tree enters the leaf
indexed by the entire word, including the unique empty word when `m = 0`. -/
private theorem walk_tree {m : ℕ} {β : Type} (step : β → β)
    (node : TreeNode m → β) (leaf : V m → β) (z : V m)
    (next : ∀ u, step (node u) = treeAt node leaf (Fin.snoc u.2 (z u.1))) :
    step^[m] (treeAt node leaf (0 : V 0)) = leaf z := by
  have partial_run : ∀ (j : ℕ) (hj : j ≤ m),
      step^[j] (treeAt node leaf (0 : V 0)) = treeAt node leaf (z ∘ Fin.castLE hj) := by
    intro j hj
    induction j with
    | zero =>
      rw [Subsingleton.elim (0 : V 0) (z ∘ Fin.castLE hj)]
      rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
      have h : j < m := hj
      rw [treeAt, dite_eq_left h, next]
      exact congrArg (treeAt node leaf) (Fin.snoc_init_self (z ∘ Fin.castLE hj))
  rw [partial_run m le_rfl, treeAt, dite_eq_right (lt_irrefl m)]
  rfl

private abbrev Vertex (p : ℕ) {t : ℕ} (R : Set (V t → F)) :=
  TreeNode p ⊕ (R × TreeNode t)

variable {p t : ℕ} {R : Set (V t → F)}

private def vertexCoord : Vertex p R → Fin (p + t)
  | .inl u => Fin.castAdd t u.1
  | .inr (_, u) => Fin.natAdd p u.1

private def suffixAt (r : R) {j : ℕ} (w : V j) : Vertex p R ⊕ F :=
  treeAt (fun u => .inl (.inr (r, u))) (fun y => .inr (r.val y)) w

private def prefixAt (res : V p → R) {j : ℕ} (w : V j) : Vertex p R ⊕ F :=
  treeAt (fun u => .inl (.inl u)) (fun x => suffixAt (res x) (0 : V 0)) w

private def treeBranch (res : V p → R) : Vertex p R → F → Vertex p R ⊕ F
  | .inl u, a => prefixAt res (Fin.snoc u.2 a)
  | .inr (r, u), a => suffixAt r (Fin.snoc u.2 a)

private theorem branch_increases (res : V p → R) (u : Vertex p R) (a : F) (v : Vertex p R)
    (h : treeBranch res u a = .inl v) : vertexCoord u < vertexCoord v := by
  rcases u with u | ⟨r, u⟩
  · simp only [treeBranch, prefixAt, suffixAt, treeAt] at h
    split at h
    · cases h
      exact Nat.lt_succ_self u.1.val
    · split at h
      · cases h
        exact u.1.isLt
      · contradiction
  · simp only [treeBranch, suffixAt, treeAt] at h
    split at h
    · cases h
      exact (Fin.natAdd_lt_natAdd_iff p).mpr (Nat.lt_succ_self u.1.val)
    · contradiction

private theorem walk_trees (res : V p → R) (x : V (p + t)) :
    (readStep vertexCoord (treeBranch res) x)^[p + t] (prefixAt res (0 : V 0)) =
      .inr ((res (x ∘ Fin.castAdd t)).val (x ∘ Fin.natAdd p)) := by
  let step := readStep vertexCoord (treeBranch res) x
  let r := res (x ∘ Fin.castAdd t)
  have first : step^[p] (prefixAt res (0 : V 0)) = suffixAt r (0 : V 0) :=
    walk_tree step (fun u => .inl (.inl u)) (fun w => suffixAt (res w) (0 : V 0))
      (x ∘ Fin.castAdd t) (fun _ => rfl)
  have last : step^[t] (suffixAt r (0 : V 0)) = .inr (r.val (x ∘ Fin.natAdd p)) :=
    walk_tree step (fun u => .inl (.inr (r, u))) (fun y => .inr (r.val y))
      (x ∘ Fin.natAdd p) (fun _ => rfl)
  rw [← first, ← Function.iterate_add_apply, Nat.add_comm t p] at last
  exact last

private theorem vertex_bounds (p : ℕ) {H : ℕ} [Nonempty R] (bound : Nat.card R ≤ 2 ^ H) :
    p + t ≤ Nat.card (Vertex p R) ∧ Nat.card (Vertex p R) ≤ 2 ^ p + 2 ^ (H + t) := by
  have tree_bounds (m : ℕ) : m ≤ Nat.card (TreeNode m) ∧ Nat.card (TreeNode m) ≤ 2 ^ m := by
    have count := card_tree m
    have lower := Nat.lt_two_pow_self (n := m)
    omega
  unfold Vertex
  rw [Nat.card_sum, Nat.card_prod, pow_add]
  constructor
  · exact Nat.add_le_add (tree_bounds p).1
      ((tree_bounds t).1.trans (Nat.le_mul_of_pos_left _ Nat.card_pos))
  · exact Nat.add_le_add (tree_bounds p).2 (Nat.mul_le_mul bound (tree_bounds t).2)

/-- A full tree on the first `p` bits can share a single tree on the last `t` bits
among all prefixes with the same residual function. -/
theorem coordinate_program_of_residuals : CoordinateProgramOfResiduals := by
  intro p t H f bound
  let R := Set.range (suffixResidual p t f)
  let res : V p → R := Set.rangeFactorization (suffixResidual p t f)
  obtain ⟨enough, size⟩ := vertex_bounds (R := R) p bound
  have computes (x : V (p + t)) :
      (readStep vertexCoord (treeBranch res) x)^[Nat.card (Vertex p R)]
        (prefixAt res (0 : V 0)) = .inr (f x) := by
    have output : (res (x ∘ Fin.castAdd t)).val (x ∘ Fin.natAdd p) = f x :=
      congrArg f (Fin.append_castAdd_natAdd (m := p) (n := t) (f := x))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' enough
    rw [hk, Function.iterate_add_apply, walk_trees, output]
    exact Function.iterate_fixed (f := readStep vertexCoord (treeBranch res) x)
      (x := .inr (f x)) rfl k
  obtain ⟨P, coordinate, correct⟩ := program_of_order vertexCoord (prefixAt res (0 : V 0))
    (treeBranch res) (branch_increases res) f computes
  exact ⟨_, P, coordinate, correct, size⟩

end PolynomialSums
