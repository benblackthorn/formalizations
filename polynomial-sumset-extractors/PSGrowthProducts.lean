module

public import PSRows
import Mathlib.Algebra.Field.ZMod

/-! Orthogonality of row products and surjectivity of the first projection. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a m l d : ℕ}

private def rowsOn (X Z : Fin l → V a) (s : Finset (Fin a)) : DualRow l :=
  (fun i => mon (X i) s, fun i => ∑ j ∈ s, Z i j * mon (X i) (s.erase j))

private theorem productRow_project (e : Fin m ↪ Fin a) (X Z : Fin l → V a) (t : Term m d) :
    productRow d (project e X) (project e Z) t = rowsOn X Z (t.val.map e) := by
  apply Prod.ext
  · funext i
    simp only [productRow, values, mon, project, Function.comp_apply, rowsOn, Finset.prod_map]
  · funext i
    simp only [productRow, tangent, project, Function.comp_apply, rowsOn, Finset.sum_map,
      ← Finset.map_erase, mon, Finset.prod_map]

private theorem rowsOn_insert (X Z : Fin l → V a) (s : Finset (Fin a)) {j : Fin a}
    (hj : j ∉ s) :
    rowsOn X Z (insert j s) =
      dualMul (fun i => X i j, fun i => Z i j) (rowsOn X Z s) := by
  apply Prod.ext
  · funext i
    exact Finset.prod_insert hj
  · funext i
    simp only [rowsOn, dualMul, Pi.add_apply, Pi.mul_apply, Finset.sum_insert hj,
      Finset.erase_insert hj]
    rw [add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hjk : j ≠ k := fun h => hj (h.symm ▸ hk)
    have hnot : j ∉ s.erase k := fun h => hj (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hjk, mon, Finset.prod_insert hnot, mul_left_comm]
    rfl

private def pairing (r : DualRow l) : DualRow l →ₗ[F] F where
  toFun s := dotProduct r.1 s.2 + dotProduct r.2 s.1
  map_add' s t := by
    simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c s := by
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_add, RingHom.id_apply]

private theorem pairing_rowsOn {X Z : Fin l → V a} (h : RelationAt d X Z)
    (s : Finset (Fin a)) (hs : s.card ≤ d) {j : Fin a} (hj : j ∉ s) :
    pairing (fun i => X i j, fun i => Z i j) (rowsOn X Z s) = 0 := by
  let t : Term a (d + 1) := ⟨insert j s, by
    rw [Finset.card_insert_of_notMem hj]
    exact Nat.succ_le_succ hs⟩
  have heq : ∑ i, (rowsOn X Z (insert j s)).2 i = 0 := by
    have ht := congrFun h t
    rw [Finset.sum_apply] at ht
    exact ht
  rw [rowsOn_insert X Z s hj] at heq
  simpa only [dualMul, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using! heq

private theorem orthogonal_iff (P : Submodule F (DualRow l)) (r : DualRow l) :
    r ∈ orthogonalRows P ↔ P ≤ LinearMap.ker (pairing r) := by
  constructor
  · exact fun h _ hs => h _ hs
  · exact fun h _ hs => h hs

private theorem notMem_mapped {e : Fin m ↪ Fin a} {j : Fin a}
    (hj : j ∉ Set.range e) (s : Finset (Fin m)) : j ∉ s.map e := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact hj ⟨i, hi⟩

/-- A relation makes each remaining row orthogonal to products of the selected rows. -/
theorem RelationAt.orthogonal_initial {X Z : Fin l → V a} (h : RelationAt d X Z)
    {e : Fin m ↪ Fin a} {j : Fin a} (hj : j ∉ Set.range e) :
    (fun i => X i j, fun i => Z i j) ∈ orthogonalRows
      (Submodule.span F (Set.range (productRow d (project e X) (project e Z)))) := by
  rw [orthogonal_iff, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  rw [productRow_project]
  exact pairing_rowsOn h _ (by rw [Finset.card_map]; exact t.property) (notMem_mapped hj _)

/-- Adjoining one row preserves orthogonality for every distinct remaining row. -/
theorem RelationAt.orthogonal_adjoin {X Z : Fin l → V a} (h : RelationAt d X Z)
    (hd : 2 ≤ d) {e : Fin m ↪ Fin a} {j k : Fin a} (hj : j ∉ Set.range e)
    (hk : k ∉ Set.range e) (hjk : j ≠ k) {P : Submodule F (DualRow l)}
    (hp : (fun i => X i j, fun i => Z i j) ∈ orthogonalRows P) :
    (fun i => X i j, fun i => Z i j) ∈ orthogonalRows
      (adjoinRow d (project e X) (project e Z) P (fun i => X i k, fun i => Z i k)) := by
  rw [orthogonal_iff, adjoinRow]
  refine sup_le ((orthogonal_iff _ _).mp hp) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t, rfl⟩
  dsimp only
  have hk' := notMem_mapped hk t.val
  rw [productRow_project, ← rowsOn_insert X Z _ hk']
  apply LinearMap.mem_ker.mpr
  apply pairing_rowsOn h
  · rw [Finset.card_insert_of_notMem hk', Finset.card_map]
    have := t.property
    omega
  · exact fun hmem => (Finset.mem_insert.mp hmem).elim hjk (notMem_mapped hj _)

/-- Independent evaluation vectors give all first components in the initial span. -/
theorem initial_products_surjective {X : Fin l → V m} (Z : Fin l → V m)
    (h : LinearIndependent F (fun i => values d (X i))) (x : V l) :
    ∃ z : V l, (x, z) ∈ Submodule.span F (Set.range (productRow d X Z)) := by
  let A : Matrix (Fin l) (Term m d) F := Matrix.of fun i => values d (X i)
  have hA : LinearIndependent F A.row := h
  obtain ⟨c, rfl⟩ := hA.mulVec_surjective x
  let y := ∑ t, c t • productRow d X Z t
  have hfirst : y.1 = A.mulVec c := by
    funext i
    simp only [y, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply,
      productRow, smul_eq_mul, Matrix.mulVec, dotProduct, A, Matrix.of_apply, mul_comm]
  refine ⟨y.2, ?_⟩
  rw [← hfirst, Prod.mk.eta]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

end PolynomialSums
