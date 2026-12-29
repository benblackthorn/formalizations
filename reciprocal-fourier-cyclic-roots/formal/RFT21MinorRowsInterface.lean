module

public import RFT21MinorLettersInterface
public import RFT21MinorDualInterface

public section

/- Restriction and its bilinear transpose. Zero in the primal
   coordinate means contraction, zero in the opposite one deletion. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Minor
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Linear restriction from the given subspace to the remaining coordinates. -/
@[expose] def restrict (e : ι) (V : Submodule ℂ (ι → ℂ)) : V →ₗ[ℂ] (Rest e → ℂ) where
  toFun v := trim e v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Subspace obtained by forgetting the distinguished coordinate. -/
@[expose] def deleted (e : ι) (V : Submodule ℂ (ι → ℂ)) := LinearMap.range (restrict e V)
/-- Dual of deletion on the dual subspace. -/
@[expose] def contracted (e : ι) (V : Submodule ℂ (ι → ℂ)) := dual (deleted e (dual V))

variable {V : Submodule ℂ (ι → ℂ)} {e : ι}

theorem zero_pair {c : Rest e → ℂ} :
    off (deleted e V) c ↔ off V (place e 0 c) := by
  constructor
  · intro h v
    rw [rest_sum e,placed,zero_mul,zero_add]
    simp only [stayed]
    exact h ⟨trim e v.val,v,rfl⟩
  · intro h v
    obtain ⟨u,hu⟩ : ∃ u : V, trim e u.val = v.val := v.property
    have k := h u
    rw [rest_sum e,placed,zero_mul,zero_add] at k
    simp only [stayed] at k
    rw [← hu]
    exact k

theorem contract_mem {u : Rest e → ℂ} :
    u ∈ contracted e V ↔ place e 0 u ∈ V := by
  calc
    _ ↔ place e 0 u ∈ dual (dual V) := zero_pair (V:=dual V)
    _ ↔ _ := by rw [double]

omit [Fintype ι] [DecidableEq ι] in
theorem restricted_mem (v : V) : trim e v.val ∈ deleted e V := ⟨v,rfl⟩

theorem restricted_off {a : ι → ℂ} (ha : a ∈ dual V) (z : a e = 0) :
    off (deleted e V) (trim e a) := by
  apply zero_pair.mpr
  have eq : place e 0 (trim e a) = a :=
    determine e ((placed _ _ _).trans z.symm) (fun k => stayed e _ _ k)
  rw [eq]
  exact ha

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {x d : ι → R}

theorem project_deleted (h : LinearRows V x d) (cut : d e = 0) :
    LinearRows (deleted e V) (trim e x) (trim e d) := by
  constructor
  · intro c hc
    have z := h.left _ (zero_pair.mp hc)
    rw [rest_sum e,placed,zero_smul,zero_add] at z
    simp only [stayed] at z
    exact z
  · intro v
    obtain ⟨u,hu⟩ : ∃ u : V, trim e u.val = v.val := v.property
    have z := h.right u
    rw [rest_sum e,cut,smul_zero,zero_add] at z
    rw [← hu]
    exact z

theorem project_contracted (h : LinearRows V x d) (cut : x e = 0) :
    LinearRows (contracted e V) (trim e x) (trim e d) :=
  flip (project_deleted (flip h) cut)

end Deletion.Minor
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
