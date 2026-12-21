module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADCost
public import ADBlockStep
import ADConditional
import ADFibres

/-! Conditional independence under the return law. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

section
variable {I U V W : Type} [Fintype I] [Fintype U] [Fintype V] [Fintype W]

/-- Conditioning normalizes each nonempty fibre of a joint law. -/
theorem mass_cond (p : Law I) (X : I → U) (S : I → W) (x : U) (s : W) :
    pmass (condLaw p S s).mass X x * pmass p.mass S s =
      pushMass p (fun i => (X i, S i)) (x,s) := by
  rw [pushMass_eq, pmass, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : X i = x <;> simp [hx, pmass_mul_condLaw_mass]

/-- Conditioning on the common label splits a product restricted to matching labels. -/
theorem factor_cond (p : Law I) (X : I → U) (Y : I → V) (c : U → W) (d : V → W)
    (f : U → ℝ) (g : V → ℝ)
    (hj : ∀ x y, pushMass p (fun i => (X i, Y i)) (x,y) =
      if c x = d y then f x * g y else 0) (s : W) (hs : 0 < pmass p.mass (fun i => c (X i)) s)
    (x : U) (y : V) :
    let m := condLaw p (fun i => c (X i)) s
    pmass m.mass (fun i => (X i, Y i)) (x,y) = pmass m.mass X x * pmass m.mass Y y := by
  let S := fun i => c (X i)
  let l := pmass p.mass S s
  have he : pushMass p (fun i => ((X i, Y i), S i)) ((x,y),s) =
      pushMass p (fun i => (X i, Y i, c (X i))) (x,y,s) := by
    rw [pushMass_eq, pushMass_eq]
    simp [S, and_assoc]
  have he' : l = pushMass p (fun i => c (X i)) s := by rw [pushMass_eq]; rfl
  let m := condLaw p S s
  change pmass m.mass (fun i => (X i, Y i)) (x,y) = pmass m.mass X x * pmass m.mass Y y
  apply mul_right_cancel₀ (show l * l ≠ 0 from (mul_pos hs hs).ne')
  rw [← mul_assoc, mul_mul_mul_comm (pmass m.mass X x), mass_cond, mass_cond, mass_cond, he, he']
  exact condIndep_of_factor p X Y c d f g hj x y s

omit [Fintype U] in
/-- The marginal of a pair at the first coordinate. -/
theorem marginal_sum (p : Law I) (X : I → U) (Y : I → V) (x : U) :
    ∑ y, pmass p.mass (fun i => (X i, Y i)) (x,y) = pmass p.mass X x := by
  unfold pmass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X i = x <;> simp [h]

omit [Fintype U] [Fintype W] in
/-- An independent pair remains independent of a third variable after dropping a component. -/
theorem marginal_indep (p : Law I) (X : I → U) (Y : I → V) (Z : I → W)
    (h : ∀ u v w, pmass p.mass (fun i => ((X i, Y i), Z i)) ((u,v),w) =
      pmass p.mass (fun i => (X i, Y i)) (u,v) * pmass p.mass Z w) (w : W) (u : U) :
    pmass p.mass (fun i => (Z i, X i)) (w,u) = pmass p.mass Z w * pmass p.mass X u := by
  rw [← marginal_sum p (fun i => (Z i,X i)) Y, ← marginal_sum p X Y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm, ← h u v w]
  unfold pmass
  simp only [Prod.mk.injEq, and_assoc, and_comm, and_left_comm]

end

/-- The last two sums can be dependent. Conditioning on their sum makes the first
of them independent of the entire initial tuple. -/
theorem block_indep {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a : ℕ) (s : G)
    (hs : 0 < pmass (blockReturn p a).mass (fun i => blockY₁ i + blockY₂ i) s) :
    let u := condLaw (blockReturn p a) (fun i => blockY₁ i + blockY₂ i) s
    ∀ z y, pmass u.mass (fun i => (headPart i, blockY₁ i)) (z,y) =
      pmass u.mass headPart z * pmass u.mass blockY₁ y := by
  let X := fun i : BlockTuple G k a => (blockY₁ i, blockY₂ i)
  let Z : BlockTuple G k a → Fin (2*a*k) → G := headPart
  let c := fun y : G × G => y.1 + y.2
  let d := fun z : Fin (2*a*k) → G => -(∑ i, z i)
  let u := sumMass (fun i => differenceLaw (cycleLaws p a i))
  let f := fun y : G × G => u y.1 * u y.2
  let g := fun z : Fin (2*a*k) → G =>
    (∏ i, (differenceLaw (cycleLaws p (2*a) i)).mass (z i)) /
      (∑ w, repeatedMass p (4*a) w ^ 2)
  have hj (y : G × G) (z : Fin (2*a*k) → G) :
      pushMass (blockReturn p a) (fun i => (X i, Z i)) (y,z) =
      if c y = d z then f y * g z else 0 := by
    have h := pushMass_blockReturn_joint p a z y
    rw [pushMass_eq] at h ⊢
    simp only [Prod.mk.injEq] at h ⊢
    have he : c y = d z ↔ ∑ i, z i = -(y.1 + y.2) := by
      unfold c d
      rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]
    simp only [he, mul_comm (f y)]
    simpa only [X, Z, and_comm] using h
  exact marginal_indep _ blockY₁ blockY₂ headPart
    (fun x y => factor_cond (blockReturn p a) X Z c d f g hj s hs (x,y))

/-- The entropy bound for a form on the first two blocks, conditioned on the sum of the rest. -/
theorem block_forms {G : Type} [Fintype G] [AddCommGroup G] {k : ℕ}
    (p : Fin k → Law G) (a q : ℕ) (c : Fin (2*a*k) → Fin q) :
    let μ := blockReturn p a
    let S := fun x : BlockTuple G k a => blockY₁ x + blockY₂ x
    ∑ s, pmass μ.mass S s * ent ((condLaw μ S s).map headPart) (fun z =>
      ∑ i, (c i).val • z i) ≤ scaleBound p q a := by
  refine conditional_forms (blockReturn p a) headPart blockY₁ blockY₂
    (repeatedCollision p (4*a)) (repeatedCollision p a) ?_ ?_ ?_ ?_
    (block_subsets p a) (block_indep p a) q c
  · simpa using block_ent p a (fun _ => False) True True
  · simpa using block_ent p a (fun _ => False) True False
  · simpa using block_ent p a (fun _ => False) False True
  · intro x _
    have h := pushMass_blockReturn_pair_le_rpow p a (blockY₁ x, blockY₂ x)
    rw [← classMass_comp] at h
    exact h

/-- The scale inequality needed for Lemma 4.1. -/
theorem list_scale_holds :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℕ, 2 ≤ q → listScale q A := by
  obtain ⟨C,hC,hcomp⟩ := compression_on_fibres
  obtain ⟨A,hA,hexp⟩ := record_exponent hC
  refine ⟨A,hA,?_⟩
  intro q hq G _ _ kill k hk p s hs a ha
  have ha1 : 1 ≤ a := by
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    exact_mod_cast (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq' hA) hs).trans ha
  have ht : 1 ≤ 2*a*k := by
    exact Nat.mul_pos (Nat.mul_pos (by decide) ha1) hk
  let S := fun x : BlockTuple G k a => blockY₁ x + blockY₂ x
  obtain ⟨B, hB, hr⟩ := hcomp q _ hq ht G kill _ (blockReturn p a) S headPart
    (scaleBound p q a) (block_forms p a q)
  refine cost_of_record p (blockReturn p a) B hs ha1
    ((mul_le_mul_of_nonneg_right (hexp q hq) (zero_le_one.trans hs)).trans ha)
    (collision_le_scaleBound p q a) hB ?_
  have hS : ent (blockReturn p a) S ≤ repeatedCollision p (4*a) := by
    simpa [S] using block_ent p a (fun _ => False) True True
  exact (block_record p a B S).trans (by linarith only [hr, hS])

end ApproximateDuality
