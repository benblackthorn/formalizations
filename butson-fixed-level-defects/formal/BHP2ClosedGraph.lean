module

public import BHP2BeamGraph
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Separation.Basic

public section

noncomputable section
namespace BHP2Finite.Frame
variable {G Ω X : Type*} [Group G] (F : Frame G Ω X)

private theorem graph_equiv (J : Subgroup G) (K : Subgroup (Equiv.Perm Ω))
    (op : J ≤ F.operators K) (perm : K ≤ F.permutations J) :
    ∃ e : J ≃* K, ∀ g : J, F.tracks g.val (e g).val := by
  have toSite (g : J) : ∃ p : K, F.tracks g.val p.val := op g.property
  have toGroup (p : K) : ∃ g : J, F.tracks g.val p.val := perm p.property
  let f := fun g => Classical.choose (toSite g)
  let t := fun p => Classical.choose (toGroup p)
  have hf (g : J) : F.tracks g.val (f g).val := Classical.choose_spec (toSite g)
  have ht (p : K) : F.tracks (t p).val p.val := Classical.choose_spec (toGroup p)
  let e : J ≃* K :=
    { toFun := f
      invFun := t
      left_inv := fun g => Subtype.ext (F.uniq_op (ht (f g)) (hf g))
      right_inv := fun p => Subtype.ext (F.uniq_perm (hf (t p)) (ht p))
      map_mul' := fun g h =>
        Subtype.ext (F.uniq_perm (hf (g*h)) (F.tracks_mul (hf g) (hf h))) }
  exact ⟨e, hf⟩

theorem finite_operators (K : Subgroup (Equiv.Perm Ω)) [Finite K] :
    Finite ↥(F.operators K) := by
  have matchSite (g : F.operators K) : ∃ p : K, F.tracks g.val p.val := g.property
  let c := fun g => Classical.choose (matchSite g)
  have hc (g : F.operators K) : F.tracks g.val (c g).val :=
    Classical.choose_spec (matchSite g)
  apply Finite.of_injective c
  intro g h eq
  have old := hc g
  rw [eq] at old
  exact Subtype.ext (F.uniq_op old (hc h))

variable [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]

/-- The physical graph projection is closed because it is finite. No
    closed-image theorem or continuity of an inverse basis change is used. -/
theorem transfer {W : Type*} (A : W → G) (s : W → Equiv.Perm Ω)
    [hs : Finite ↥(Subgroup.closure (Set.range s))]
    (read : ∀ w, F.tracks (A w) (s w)⁻¹) :
    let J := (Subgroup.closure (Set.range A)).topologicalClosure
    let K := Subgroup.closure (Set.range s)
    ∃ e : J ≃* K, ∀ g : J, F.tracks g.val (e g).val := by
  intro J K
  let : Finite K := hs
  have op : J ≤ F.operators K := by
    apply Subgroup.topologicalClosure_minimal
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨w, rfl⟩
      have hw : s w ∈ K := Subgroup.subset_closure (k := Set.range s) ⟨w, rfl⟩
      exact ⟨⟨_, K.inv_mem hw⟩, read w⟩
    · apply Set.Finite.isClosed
      let : Finite ↥(F.operators K) := F.finite_operators K
      exact Set.finite_def.mpr ⟨Fintype.ofFinite ↥(F.operators K)⟩
  have perm : K ≤ F.permutations J := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w, rfl⟩
    have hw : A w ∈ J :=
      (Subgroup.closure (Set.range A)).le_topologicalClosure
        (Subgroup.subset_closure (k := Set.range A) ⟨w, rfl⟩)
    have h := F.tracks_inv (read w)
    rw [inv_inv] at h
    exact ⟨⟨_, J.inv_mem hw⟩, h⟩
  exact F.graph_equiv J K op perm

end BHP2Finite.Frame
