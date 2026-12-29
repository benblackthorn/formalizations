module

public import RFCompactSignature
import Mathlib.Topology.Separation.Hausdorff

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness

open Module Filter Topology Escape

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Module.Dual ℂ E) {w : I → ℂ}

variable {J : Type*} (p : J → E)

/-- Pairwise disjoint, scalar-invariant ambient opens about the
prescribed projective points. -/
structure Tubes where
  /-- Region assigned to each index of the neighbourhood family. -/
  region : J → Set E
  open_region : ∀ j, IsOpen (region j)
  centre_mem : ∀ j, p j ∈ region j
  scalar : ∀ j x (c : ℂ), c ≠ 0 → (c • x ∈ region j ↔ x ∈ region j)
  unique : ∀ j k x, x ∈ region j → x ∈ region k → j = k

theorem signature_open {U : Set (Dual ℂ E → ℝ)} (ho : IsOpen U) :
    IsOpen {x : E | x ≠ 0 ∧ signature x ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, hxU⟩
  have hn : ∀ᶠ z in 𝓝 x, z ≠ 0 := isOpen_ne.mem_nhds hx
  have hs : ∀ᶠ q in 𝓝 (signature x), q ∈ U := ho.mem_nhds hxU
  exact hn.and ((signature_continuous hx).eventually hs)

theorem separate [Finite J] (hne : ∀ j, p j ≠ 0)
    (hd : ∀ j k (c : ℂ), c ≠ 0 → c • p j = p k → j = k) :
    Nonempty (Tubes p) := by
  let f := fun j => signature (p j)
  have hf : Function.Injective f := by
    intro j k he
    obtain ⟨c, hc, heq⟩ := signature_line (hne j) (hne k) he
    exact hd j k c hc heq
  obtain ⟨U, hU, hdis⟩ := (Set.finite_range f).t2_separation
  refine ⟨⟨fun j => {x | x ≠ 0 ∧ signature x ∈ U (f j)},
    fun j => signature_open (hU (f j)).2,
    fun j => ⟨hne j, (hU (f j)).1⟩, ?_, ?_⟩⟩
  · intro j x c hc
    simp only [Set.mem_ofPred_eq, signature_scale x c hc, ne_eq, smul_eq_zero,
      or_iff_right hc]
  · intro j k x hj hk
    by_contra h
    have hs := hdis (Set.mem_range_self j) (Set.mem_range_self k) (fun he => h (hf he))
    exact Set.disjoint_left.mp hs hj.2 hk.2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Compactness
