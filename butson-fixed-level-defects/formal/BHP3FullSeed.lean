module

public import BHP3FullLeak

public section

/- Fixed vectors, as distinct from commuting endomorphisms. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed Paired

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Linear subspace fixed pointwise by the specified operator. -/
@[expose] def still (A : V →ₗ[ℂ] V) : Submodule ℂ V where
  carrier := {x | A x = x}
  zero_mem' := map_zero A
  add_mem' := by
    intro x y hx hy
    change A x = x at hx
    change A y = y at hy
    change A (x+y) = x+y
    rw [map_add,hx,hy]
  smul_mem' := by
    intro c x hx
    change A x = x at hx
    change A (c • x) = c • x
    rw [map_smul,hx]

theorem still_iff (A : V →ₗ[ℂ] V) (x : V) : x ∈ still A ↔ A x = x := Iff.rfl

/-- Intersection of the fixed spaces over the four nonzero exponents. -/
noncomputable def stillAll (A : F → V →ₗ[ℂ] V) : Submodule ℂ V :=
  ⨅ u : F, ⨅ _hu : u ≠ 0, still (A u)

theorem stillAll_iff (A : F → V →ₗ[ℂ] V) (x : V) :
    x ∈ stillAll A ↔ ∀ u : F, u ≠ 0 → A u x = x := by
  simp only [stillAll,Submodule.mem_iInf,still_iff]

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Send gauge parameters to fixed vectors of the physical operator. -/
noncomputable def intoSeed : Gauge →ₗ[ℂ] still (op ζ hζ 1) where
  toFun g := ⟨veil g,(fixed_original ζ hζ _).mpr ⟨g,rfl⟩⟩
  map_add' x y := Subtype.ext (map_add veil x y)
  map_smul' c x := Subtype.ext (map_smul veil c x)

theorem seed_bijective : Function.Bijective (intoSeed ζ hζ) := by
  constructor
  · intro x y e
    apply sub_eq_zero.mp
    have he : veil x = veil y := congrArg Subtype.val e
    apply veil_zero
    rw [map_sub,he,sub_self]
    exact (mem_centered _).mp centered.zero_mem
  · intro x
    obtain ⟨g,e⟩ := (fixed_original ζ hζ _).mp x.property
    exact ⟨g,Subtype.ext e.symm⟩

theorem all_seed : stillAll (op ζ hζ) = still (op ζ hζ 1) := by
  apply Submodule.ext
  intro x
  rw [stillAll_iff,still_iff]
  constructor
  · exact fun h => h 1 (by decide)
  · intro h u hu
    obtain ⟨g,rfl⟩ := (fixed_original ζ hζ _).mp h
    exact fixed_unit ζ hζ hu (fun i => g (.inl i)) (tail g)

theorem seed_dimensions :
    Module.finrank ℂ (still (op ζ hζ 1)) = 19 ∧
    Module.finrank ℂ (stillAll (op ζ hζ)) = 19 := by
  have e := reciprocal (intoSeed ζ hζ) (seed_bijective ζ hζ).1 (seed_bijective ζ hζ).2
  rw [all_seed,← e.finrank_eq,Module.finrank_fintype_fun_eq_card,marker_card]
  exact ⟨rfl,rfl⟩

end BHP3Rect.Full
