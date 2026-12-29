module

public import Order25GapPairOrdinary
import Order25GapPairLapRank
import Order25LinesEntries

public section

/- On arbitrary ordered exponents the residual weight has one
   row-difference factor. The actual column map just reorders the sum. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (Gram tone tone_sub tone_add tone_zero)
open scoped ComplexConjugate

/-- Both rows and columns of the evaluated matrix have Gram matrix 25 times the identity. -/
@[expose]
def Complete (A : EMatrix) : Prop :=
  Gram (entries phase A) ∧ Gram (entries phase (transposed A))

variable {A B : EMatrix} {r t : Equiv.Perm Axis} {a b : Axis → F}

theorem gram_chart (T : PhaseTable) : Complete (chart T) := by
  have e := Strips.grams (Strips.centerTable T) 1 one_ne_zero
  rw [Strips.raw_one,Strips.place_back] at e
  exact e

theorem gram_flip (h : Complete A) : Complete (transposed A) := ⟨h.2,h.1⟩

theorem multiplier (e : Read A B r t a b) (i k j : Axis) :
    entries phase B i j * conj (entries phase B k j) =
      tone (a i-a k) * (entries phase A (r i) (t j) * conj (entries phase A (r k) (t j))) := by
  change tone (B i j) * conj (tone (B k j)) =
    tone (a i-a k) * (tone (A (r i) (t j)) * conj (tone (A (r k) (t j))))
  rw [← tone_sub,← tone_sub,← tone_add,e i j,e k j]
  exact congrArg tone (by ring)

theorem gram_map (e : Read A B r t a b) (g : Gram (entries phase A)) :
    Gram (entries phase B) := by
  intro i k
  let H := entries phase A
  let f := fun j => H (r i) j * conj (H (r k) j)
  calc
    _ = tone (a i-a k) * ∑ j, f (t j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => multiplier e i k j
    _ = tone (a i-a k) * (if r i=r k then 25 else 0) := by
      rw [Equiv.sum_comp t f]
      exact congrArg (fun z : ℂ => tone (a i-a k)*z) (g (r i) (r k))
    _ = _ := by
      by_cases h : i=k
      · subst k
        rw [ite_eq_left rfl,ite_eq_left rfl,sub_self,tone_zero,one_mul]
      · rw [ite_eq_right (fun w => h (r.injective w)),ite_eq_right h,mul_zero]

theorem gram_compare (h : Compare A B) (g : Complete A) : Complete B := by
  obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
  exact ⟨gram_map e g.1,gram_map (read_flip e) g.2⟩

variable {K : Type} [Field K]

/-- Pull back the velocity matrix along the two site permutations. -/
def relabel (r t : Equiv.Perm Axis) (X : Matrix Axis Axis K) : Matrix Axis Axis K :=
  Matrix.of fun i j => X (r i) (t j)

omit [Field K] in
theorem relabel_at (r t : Equiv.Perm Axis) (X : Matrix Axis Axis K) (i j : Axis) :
    relabel r t X i j = X (r i) (t j) := by rfl

omit [Field K] in
theorem relabel_back (r t : Equiv.Perm Axis) (X : Matrix Axis Axis K) :
    relabel r.symm t.symm (relabel r t X) = X := by
  apply Matrix.ext
  intro i j
  change X (r (r.symm i)) (t (t.symm j)) = X i j
  rw [r.apply_symm_apply,t.apply_symm_apply]

theorem tangent_map (e : Read A B r t a b) (σ : K →+* ℂ) {X : Matrix Axis Axis K}
    (h : X ∈ tangent σ (entries phase A)) :
    relabel r t X ∈ tangent σ (entries phase B) := by
  intro i k ne
  let H := entries phase A
  let f := fun j => H (r i) j * conj (H (r k) j) * (σ (X (r i) j) - σ (X (r k) j))
  calc
    _ = tone (a i-a k) * ∑ j, f (t j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [multiplier e i k j,mul_assoc]; rfl
    _ = 0 := by
      have z : (∑ j, f j) = 0 := h (r i) (r k) (fun d => ne (r.injective d))
      rw [Equiv.sum_comp t f,z,mul_zero]

/-- An ordinary exponent change transports velocities by its row and column permutations. -/
def ordinaryFrame (e : Read A B r t a b) (σ : K →+* ℂ) :
    ↥(tangent σ (entries phase A)) ≃ₗ[K] ↥(tangent σ (entries phase B)) where
  toFun x := ⟨relabel r t x.val,tangent_map e σ x.property⟩
  invFun y := ⟨relabel r.symm t.symm y.val,tangent_map (read_back e) σ y.property⟩
  left_inv x := Subtype.ext (relabel_back r t x.val)
  right_inv y := Subtype.ext (relabel_back r.symm t.symm y.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compare_full (h : Compare A B) (σ : K →+* ℂ) :
    fullDim σ (entries phase A) = fullDim σ (entries phase B) := by
  obtain ⟨r,t,a,b,e⟩ := compare_iff.mp h
  rw [full_read,full_read]
  exact (ordinaryFrame e σ).finrank_eq

theorem compare_defect (h : Compare A B) (g : Complete A)
    (K : Type) [Field K] [Algebra K ℂ] :
    defect K phase A = defect K phase B := by
  have v := compare_full h (algebraMap K ℂ)
  rw [Strips.cost_at_origin K A g.1,Strips.cost_at_origin K B (gram_compare h g).1] at v
  exact Nat.add_right_cancel v

theorem compare_signed (h : Compare A B) (g : Complete A) :
    signed phase A = signed phase B := by
  rw [signed,signed,compare_defect h g ℝ,compare_defect h g ℚ]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
