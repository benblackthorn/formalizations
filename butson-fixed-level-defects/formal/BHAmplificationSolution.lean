module

public import BHT11AmplifyStatement
import BHAmplificationQuotient

public section

/-! Each rational basis vector in one factor carries an independent copy
of the other gap quotient. Pairing with its dual reads that copy. -/

noncomputable section
namespace BHT11Amplify
open Module

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {K : Matrix I I ℂ} {H : Matrix J J ℂ}

/-- Read one copy of the quotient using the corresponding dual vector. -/
private def read (hK : hadamard K) (H : Matrix J J ℂ) (i : Slot K) :
    RealTangent (product K H) →ₗ[ℝ] Excess H :=
  (rationalPart H).mkQ.comp (contract hK (realize (dual K i)))

omit [Nonempty J] in
private theorem read_realize (hK : hadamard K) (i : Slot K) (Z : RatTangent (product K H)) :
    read hK H i (realize Z) = 0 := by
  rw [read, LinearMap.comp_apply, realize_contract, vanish]

omit [Nonempty J] in
private theorem read_weave (hK : hadamard K) (i j : Slot K) (Y : RealTangent H) :
    read hK H i (weave (realize (rationalBasis K j)) Y) =
      if i = j then (rationalPart H).mkQ Y else 0 := by
  rw [read, LinearMap.comp_apply, contract_weave, realized_dual]
  split <;> simp

omit [Nonempty J] in
private theorem read_opposite (hK : hadamard K) (i : Slot K) (j : Slot H)
    (X : RealTangent K) :
    read hK H i (weave X (realize (rationalBasis H j))) = 0 := by
  rw [read, LinearMap.comp_apply, contract_weave, map_smul, vanish, smul_zero]

private theorem lift_side (hK : hadamard K) (hH : hadamard H) (x : Slot K → Excess H) :
    ∃ Z : RealTangent (product K H), (∀ i, read hK H i Z = x i) ∧
      ∀ j, read hH K j (exchange Z) = 0 := by
  choose Y hy using fun i => (rationalPart H).mkQ_surjective (x i)
  refine ⟨∑ i, weave (realize (rationalBasis K i)) (Y i), ?_, ?_⟩
  · intro i
    simp only [map_sum, read_weave, hy, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro j
    simp only [map_sum, exchange_weave, read_opposite, Finset.sum_const_zero]

private theorem quotient_surjection (hK : hadamard K) (hH : hadamard H) :
    ∃ f : Excess (product K H) →ₗ[ℝ] ((Slot K → Excess H) × (Slot H → Excess K)),
      Function.Surjective f := by
  let f := (LinearMap.pi (read hK H)).prod ((LinearMap.pi (read hH K)).comp exchange)
  have killed : rationalPart (product K H) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let Z := rationalBasis (product K H) i
    apply LinearMap.mem_ker.mpr
    exact Prod.ext (funext fun j => read_realize hK j Z)
      (funext fun j => read_realize hH j (exchange Z))
  refine ⟨(rationalPart (product K H)).liftQ f killed, ?_⟩
  rintro ⟨x, y⟩
  obtain ⟨Z, hz, hz'⟩ := lift_side hK hH x
  obtain ⟨W, hw, hw'⟩ := lift_side hH hK y
  refine ⟨(rationalPart (product K H)).mkQ (Z + exchange W), ?_⟩
  change f (Z + exchange W) = (x, y)
  apply Prod.ext
  · funext i
    change read hK H i (Z + exchange W) = x i
    rw [map_add, hz, hw', add_zero]
  · funext j
    change read hH K j (exchange (Z + exchange W)) = y j
    rw [map_add, map_add, hz', zero_add]
    exact hw j

private theorem copies (U V : Type) [Fintype U] [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] : finrank ℝ (U → V) = Fintype.card U * finrank ℝ V := by
  rw [finrank_pi_fintype]
  simp

/-- The two families of quotient coordinates give the stated lower bound. -/
theorem amplification (hK : hadamard K) (hH : hadamard H) :
    gap (product K H) ≥ rational K * gap H + rational H * gap K := by
  obtain ⟨f, hf⟩ := quotient_surjection hK hH
  have d := LinearMap.finrank_le_finrank_of_surjective hf
  rw [finrank_prod, copies, copies, slot_count, slot_count,
    excess_dimension, excess_dimension, excess_dimension] at d
  exact d

/-- Tensor amplification for arbitrary complex Hadamard factors. -/
theorem answer : statement := by
  intro S T _ _ _ _ K H hK hH
  exact amplification hK hH

end BHT11Amplify
