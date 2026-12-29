module

public import Cyc22RadialShore
public import Cyc22TwistedLive
public import Mathlib.Data.ZMod.Basic

public section

/- Direct coefficient comparison. No field automorphism or decision
   about the archive is used to carry either vector or gauge. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Flux.Shore
open Gate

/-- Nonzero row and column factors intertwining two affine Fourier submatrices. -/
structure Law (q z : ℂ) (a b : Step) (r c : Vec) : Prop where
  row_ne : ∀ i, r i ≠ 0
  col_ne : ∀ j, c j ≠ 0
  entry : ∀ i j, coeff z (act a i) (act b j) = r i * coeff q i j * c j

variable {z q : ℂ} {a b : Step} {r c : Vec}

theorem direct (hz : IsPrimitiveRoot z 22) (a b : Step) :
    Law (z ^ (a.1*b.1).val.val) z a b (row z a b) (col z a b) := by
  refine ⟨fun i => coeff_ne hz _ _,fun j => coeff_ne hz _ _,?_⟩
  intro i j
  unfold row col coeff
  rw [← pow_mul,← pow_add,← pow_add]
  have congruence :
      (((act a i).val * (act b j).val : ℕ) : G) =
      (((act a i).val * b.2.val + (a.1*b.1).val.val * (i.val*j.val) +
        a.2.val * (b.1.val*j).val : ℕ) : G) := by
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    change (a.1.val * i + a.2) * (b.1.val * j + b.2) =
      (a.1.val * i + a.2) * b.2 + a.1.val * b.1.val * (i*j) + a.2 * (b.1.val*j)
    ring
  rw [← exp_residue hz ((act a i).val * (act b j).val),congruence,exp_residue hz]

theorem exchange (f : Law q z a b r c) : Law q z b a c r := by
  refine ⟨f.col_ne,f.row_ne,?_⟩
  intro i j
  have e := f.entry j i
  unfold coeff at e ⊢
  rw [mul_comm (act b i).val,mul_comm i.val,e]
  ring

/-- Signal transported by the inverse column move and divided by the column factor. -/
@[expose] def slideVec (b : Step) (c x : Vec) : Vec :=
  fun j => x ((act b).symm j) / c ((act b).symm j)

theorem carry_apply (b : Step) (c x : Vec) (j : G) :
    slideVec b c x (act b j) = x j / c j := by
  simp only [slideVec,Equiv.symm_apply_apply]

theorem carry_wave (f : Law q z a b r c) (x : Vec) (i : G) :
    wave z (slideVec b c x) (act a i) = r i * wave q x i := by
  symm
  unfold wave
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => act b j) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · exact fun _ _ _ _ eq => (act b).injective eq
  · intro k _
    exact ⟨_,Finset.mem_univ _,(act b).apply_symm_apply k⟩
  intro j _
  rw [f.entry,carry_apply,mul_assoc (r i * coeff q i j),
    mul_comm (c j),div_mul_cancel₀ _ (f.col_ne j),mul_assoc]

end Cyc22.LengthInterface.Boundary.Flux.Shore
end
