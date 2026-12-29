module

public import Order25SpectrumLocalSizes
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Restriction and zero extension are inverse on these exact mode spaces. This
   argument works for the straightened single clock and the unchanged simultaneous clocks. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket

open General.UniformCase (pt)

/-- Sample each allowed line at its chosen representative. -/
def project (n : Fin 6) (x : Modes) (t : Lane n) : ℂ :=
  x (home t.val).1 (home t.val).2

/-- Extend the values on allowed labels by zero on excluded labels. -/
def fromTag (n : Fin 6) (f : Lane n → ℂ) (t : Token) : ℂ :=
  if h : allowed n t then f ⟨t,h⟩ else 0

/-- Copy each allowed value to its entire line and assign zero elsewhere. -/
def inflate (n : Fin 6) (f : Lane n → ℂ) : Modes :=
  fun a p => fromTag n f (tag a p)

theorem project_inflate (n : Fin 6) (f : Lane n → ℂ) : project n (inflate n f) = f := by
  funext t
  unfold project inflate
  rw [tag_home,fromTag,dite_eq_left t.property]

theorem still_inflate (n : Fin 6) (f : Lane n → ℂ) : still n (inflate n f) := by
  constructor
  · intro a p i
    unfold inflate
    rw [tag_shift]
  · intro a p h
    apply (allowed_tag n a p).mp
    by_contra bad
    apply h
    unfold inflate fromTag
    rw [dite_eq_right bad]

theorem inflate_project (n : Fin 6) (x : Modes) (hx : still n x) :
    inflate n (project n x) = x := by
  funext a p
  unfold inflate fromTag
  by_cases h : allowed n (tag a p)
  · rw [dite_eq_left h]
    obtain ⟨i,e⟩ := home_reach a p
    change x (home (tag a p)).1 (home (tag a p)).2 = x a p
    rw [e]
    exact (hx.1 a p i).symm
  · rw [dite_eq_right h]
    symm
    by_contra hn
    exact h ((allowed_tag n a p).mpr (hx.2 a p hn))

/-- Identify a transformed solution space with independent samples on the allowed lines. -/
def samples {S : Submodule ℂ Modes} (n : Fin 6) (U : Modes ≃ₗ[ℂ] Modes)
    (e : ∀ x, x ∈ S ↔ still n (U x)) : ↥S ≃ₗ[ℂ] (Lane n → ℂ) where
  toFun x := project n (U x.val)
  invFun f := ⟨U.symm (inflate n f),(e _).mpr (by rw [U.apply_symm_apply];exact still_inflate n f)⟩
  left_inv x := by
    apply Subtype.ext
    change U.symm (inflate n (project n (U x.val))) = x.val
    rw [inflate_project n _ ((e _).mp x.property),U.symm_apply_apply]
  right_inv f := by
    change project n (U (U.symm (inflate n f))) = f
    rw [U.apply_symm_apply,project_inflate]
  map_add' x y := by
    change project n (U (x.val+y.val)) = project n (U x.val) + project n (U y.val)
    rw [map_add]; rfl
  map_smul' c x := by
    change project n (U (c • x.val)) = c • project n (U x.val)
    rw [map_smul]; rfl

theorem recover {S : Submodule ℂ Modes} (n : Fin 6) (U : Modes ≃ₗ[ℂ] Modes)
    (e : ∀ x, x ∈ S ↔ still n (U x)) : Module.finrank ℂ ↥S = Fintype.card (Lane n) := by
  rw [(samples n U e).finrank_eq,Module.finrank_pi]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.LocalPacket
end
