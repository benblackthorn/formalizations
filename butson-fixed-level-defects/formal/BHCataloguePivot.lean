module

public import BHCatalogueProofStatement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A separating coordinate or row equation reads each coefficient in a
pivot expansion. The vanishing axes leave at most 49 free entries, so the
49 independent vectors span every dephased matrix. -/

public section

noncomputable section
namespace BHCatalogue

variable {K : Type} [Field K]
variable {real : Bool} {h : K} {e : Board} {d : ℕ} {B : J → Matrix I I K}

private def ambient (K : Type) [Field K] : Submodule K (Matrix I I K) where
  carrier := {X | (∀ i, X i 0 = 0) ∧ ∀ j, X 0 j = 0}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    intro X Y hx hy
    exact ⟨fun i => by rw [Matrix.add_apply, hx.1 i, hy.1 i, add_zero],
      fun j => by rw [Matrix.add_apply, hx.2 j, hy.2 j, add_zero]⟩
  smul_mem' := by
    intro a X hx
    exact ⟨fun i => by rw [Matrix.smul_apply, hx.1 i, smul_zero],
      fun j => by rw [Matrix.smul_apply, hx.2 j, smul_zero]⟩

private theorem ambient_bound (K : Type) [Field K] :
    Module.finrank K ↥(ambient K) ≤ 49 := by
  let p : ambient K →ₗ[K] (Fin 7 × Fin 7 → K) :=
    { toFun := fun X z => X.val z.1.succ z.2.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective p := by
    intro X Y eq
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (X.property.2 j).trans (Y.property.2 j).symm
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact (X.property.1 i.succ).trans (Y.property.1 i.succ).symm
      · exact congrFun eq (i,j)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at bound
  exact bound

private def equation (real : Bool) (h : K) (e : Board) (i k : I) (t : Fin 4) :
    Matrix I I K →ₗ[K] K where
  toFun := row real h e i k t
  map_add' X Y := by
    simp only [row, Matrix.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_smul' a X := by
    simp only [row, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem reader (p : Pivot real h e d B) (u : J) :
    ∃ (s : K) (L : Matrix I I K →ₗ[K] K), s ≠ 0 ∧
      (∀ v, L (B v) = if u = v then s else 0) ∧
      (d ≤ u.val → ∀ X ∈ system real h e, L X = 0) := by
  obtain ⟨s, nz, read⟩ := p.2.2.2 u
  by_cases lt : u.val < d
  · rw [ite_eq_left lt] at read
    obtain ⟨i, j, r⟩ := read
    exact ⟨s, Matrix.entryLinearMap K K i j, nz, r, fun ge => (lt.not_ge ge).elim⟩
  · rw [ite_eq_right lt] at read
    obtain ⟨i, k, ik, t, r⟩ := read
    exact ⟨s, equation real h e i k t, nz, r, fun _ _ hx => hx.2.2 i k ik t⟩

private theorem read_sum {u : J} {s : K} (L : Matrix I I K →ₗ[K] K)
    (read : ∀ v, L (B v) = if u = v then s else 0) (c : J → K) :
    L (∑ v, c v • B v) = c u * s := by
  simp only [map_sum, map_smul, read, smul_eq_mul, mul_ite, mul_zero, Fintype.sum_ite_eq]

private theorem independent (p : Pivot real h e d B) : LinearIndependent K B := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero u
  obtain ⟨s, L, nz, read, _⟩ := reader p u
  have eq := read_sum L read c
  rw [zero, map_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right nz

private theorem fill (p : Pivot real h e d B) :
    Submodule.span K (Set.range B) = ambient K := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    exact p.2.1 u
  · rw [finrank_span_eq_card (independent p), Fintype.card_fin]
    exact ambient_bound K

private theorem first_vectors (p : Pivot real h e d B) :
    Submodule.span K (system real h e) =
      Submodule.span K (Set.range (B ∘ Fin.castLE p.1)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro X hx
    have all : X ∈ Submodule.span K (Set.range B) := by
      rw [fill p]
      exact ⟨hx.1, hx.2.1⟩
    obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp all
    rw [← eq]
    apply Submodule.sum_mem
    intro u _
    by_cases lt : u.val < d
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (show B u ∈ Set.range (B ∘ Fin.castLE p.1) from ⟨⟨u.val, lt⟩, rfl⟩))
    · obtain ⟨s, L, nz, read, kill⟩ := reader p u
      have zero := read_sum L read c
      rw [eq, kill (le_of_not_gt lt) X hx] at zero
      rw [(mul_eq_zero.mp zero.symm).resolve_right nz, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    let v := Fin.castLE p.1 u
    exact Submodule.subset_span (show B v ∈ system real h e from
      ⟨(p.2.1 v).1, (p.2.1 v).2, p.2.2.1 v u.isLt⟩)

/-- The first d pivot vectors form a basis of the dephased split system. -/
theorem Pivot.finrank (p : Pivot real h e d B) :
    Module.finrank K ↥(Submodule.span K (system real h e)) = d := by
  rw [first_vectors p,
    finrank_span_eq_card ((independent p).comp _ (Fin.castLE_injective p.1)), Fintype.card_fin]

end BHCatalogue
end
