module

public import Cyc22EraseResidueProbe

public section

/- The finite subspace is the first infinitesimal quotient only.
   The full special algebra is not assumed finite over ℂ. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical
open scoped Classical Pointwise

namespace Residue

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {c : Choice q k h w} {p : special c →ₐ[ℂ] ℂ}

theorem generate (c : Choice q k h w) (Q : special c → Prop)
    (slot : ∀ i, Q (project c (varAt i)))
    (constant : ∀ b : ℂ, Q (algebraMap ℂ _ b))
    (add : ∀ x y, Q x → Q y → Q (x+y))
    (mul : ∀ x y, Q x → Q y → Q (x*y)) (z : special c) : Q z := by
  obtain ⟨f,rfl⟩ := cover c z
  induction f using MvPolynomial.induction_on with
  | C b =>
    change Q (project c (algebraMap ℂ Poly b))
    rw [(project c).commutes]
    exact constant b
  | add f g hf hg =>
    rw [map_add]
    exact add _ _ hf hg
  | mul_X f i hf =>
    rw [map_mul]
    exact mul _ _ hf (slot i)

theorem finitely_generated (p : special c →ₐ[ℂ] ℂ) : (vanishing p).FG := by
  let T := letters.image (fun i => increment p (project c (varAt i)))
  let M := Submodule.span (special c) (↑T : Set (special c))
  have mul (x y : special c) (hy : y ∈ M) : x*y ∈ M := M.smul_mem x hy
  have gen (z : special c) : increment p z ∈ M := by
    refine generate c (fun u => increment p u ∈ M) ?_ ?_ ?_ ?_ z
    · intro i
      apply Submodule.subset_span
      change increment p (project c (varAt i)) ∈ T
      exact Finset.mem_image.mpr ⟨i,mem_letters i,rfl⟩
    · intro b
      rw [increment_at,p.commutes,show algebraMap ℂ ℂ b = b by rfl,sub_self]
      exact M.zero_mem
    · intro u v hu hv
      rw [map_add]
      exact M.add_mem hu hv
    · intro u v hu hv
      rw [change_mul]
      exact M.add_mem (mul _ _ hv) (mul _ _ hu)
  refine ⟨T,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    intro x hx
    change x ∈ T at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact increment_mem _ _
  · intro x hx
    change p x = 0 at hx
    have ex := gen x
    rw [increment_at,hx,map_zero,sub_zero] at ex
    exact ex

theorem finite_jet (p : special c →ₐ[ℂ] ℂ) : Module.Finite ℂ (First p) := by
  let T := insert (1 : First p)
    (letters.image (fun i => jet p (project c (varAt i))))
  let W := Submodule.span ℂ (↑T : Set (First p))
  have one : (1 : First p) ∈ W := by
    apply Submodule.subset_span
    change (1 : First p) ∈ T
    exact Finset.mem_insert_self _ _
  have gen (z : special c) : jet p z ∈ W := by
    refine generate c (fun u => jet p u ∈ W) ?_ ?_ ?_ ?_ z
    · intro i
      apply Submodule.subset_span
      change jet p (project c (varAt i)) ∈ T
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,mem_letters i,rfl⟩))
    · intro b
      rw [jet_at,increment_at,p.commutes,show algebraMap ℂ ℂ b = b by rfl,sub_self,map_zero]
      exact W.zero_mem
    · intro u v hu hv
      rw [map_add]
      exact W.add_mem hu hv
    · intro u v hu hv
      rw [product_jet]
      exact W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hu)
  have exhaustive (z : First p) : z ∈ W := by
    obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (square p) z
    change reduceAt p x = z at hx
    have e := W.add_mem (gen x) (W.smul_mem (p x) one)
    rw [jet_at,increment_at,map_sub,(reduceAt p).commutes,
      Algebra.smul_def,mul_one,sub_add_cancel,hx] at e
    exact e
  have fg : W.FG := ⟨T,rfl⟩
  let : Module.Finite ℂ W := ⟨(Submodule.fg_top W).mpr fg⟩
  exact Module.Finite.of_surjective W.subtype (fun z => ⟨⟨z,exhaustive z⟩,rfl⟩)

theorem cotangent (u : Site c p) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) : LocalCotangent p := by
  let : Module.Finite ℂ (First p) := finite_jet p
  let b := Module.finBasis ℂ (First p)
  intro x hx
  change p x = 0 at hx
  have z : jet p x = 0 := by
    rw [← b.sum_repr (jet p x)]
    apply Finset.sum_eq_zero
    intro i _
    let l : First p →ₗ[ℂ] ℂ :=
      { toFun := fun y => b.repr y i
        map_add' := by intro y z; rw [map_add]; rfl
        map_smul' := by intro t y; rw [map_smul]; rfl }
    have hi : b.repr (jet p x) i = 0 := zero_probe u m hq data l x
    rw [hi,zero_smul]
  rw [jet_at,increment_at,hx,map_zero,sub_zero] at z
  refine ⟨1,?_,?_⟩
  · change p 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  · rw [one_mul]
    exact (reduce_zero p x).mp z

end Residue

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
