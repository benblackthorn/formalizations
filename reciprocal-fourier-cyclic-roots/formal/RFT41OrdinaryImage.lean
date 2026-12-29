module

public import RFT41OrdinaryInjection

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

variable (n : ℕ)

/-- Image of the cover comparison on chains in the specified degree. -/
noncomputable abbrev smallRange : Submodule ℚ ((chains (s ∪ t)).X n) :=
  LinearMap.range ((comparison s t).f n).hom

theorem ranges (z : (chains (s ∪ t)).X n) :
    z ∈ smallRange s t n ↔
      ∃ (x : (chains s).X n) (y : (chains t).X n),
      ((incC (Set.subset_union_left : s ⊆ s ∪ t)).f n).hom x +
      ((incC (Set.subset_union_right : t ⊆ s ∪ t)).f n).hom y = z := by
  let π := cokernel.π (fromCommon s t)
  let f := (biprod.fst : chains s ⊞ chains t ⟶ chains s)
  let g := (biprod.snd : chains s ⊞ chains t ⟶ chains t)
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective (π.f n)).mp (by infer_instance) u
    refine ⟨(f.f n).hom v, (g.f n).hom v, ?_⟩
    have he : (π.f n ≫ (comparison s t).f n) =
        (f.f n ≫ (incC (Set.subset_union_left : s ⊆ s ∪ t)).f n) +
        (g.f n ≫ (incC (Set.subset_union_right : t ⊆ s ∪ t)).f n) := by
      rw [← HomologicalComplex.comp_f]
      change (cokernel.π (fromCommon s t) ≫ comparison s t).f n = _
      rw [comparison_fac, intoUnion, biprod.desc_eq]; rfl
    rw [← hv]
    exact (congrArg (fun a : (chains s ⊞ chains t).X n ⟶ (chains (s ∪ t)).X n =>
      a.hom v) he).symm
  · rintro ⟨x, y, rfl⟩
    refine ⟨((legS s t).f n).hom x + ((legT s t).f n).hom y, ?_⟩
    rw [map_add]
    exact congrArg₂ (· + ·)
      (congrArg (fun a : (chains s).X n ⟶ (chains (s ∪ t)).X n => a.hom x)
        (HomologicalComplex.congr_hom (legS_post s t) n))
      (congrArg (fun a : (chains t).X n ⟶ (chains (s ∪ t)).X n => a.hom y)
        (HomologicalComplex.congr_hom (legT_post s t) n))

theorem small_left (x : (chains s).X n) :
    ((incC (Set.subset_union_left : s ⊆ s ∪ t)).f n).hom x ∈ smallRange s t n :=
  (ranges s t n _).mpr ⟨x, 0, by rw [map_zero, add_zero]⟩

theorem small_right (y : (chains t).X n) :
    ((incC (Set.subset_union_right : t ⊆ s ∪ t)).f n).hom y ∈ smallRange s t n :=
  (ranges s t n _).mpr ⟨0, y, by rw [map_zero, zero_add]⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
