module

public import Cyc22EraseOrthogonal
public import Cyc22EraseSupportMask

public section

/- Pair the two literal graphs. The second graph is the bilinear
   annihilator with the minus on its TIME component. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Concatenation of a time vector and its Fourier transform. -/
@[expose] def primal (q : ℂ) (x : G → R) : Label → R
  | .inl i => x i
  | .inr j => fwd q x j

/-- Frequency coefficients paired with their negated dual transform. -/
@[expose] def opposite (q : ℂ) (u : G → R) : Label → R
  | .inl i => -(dual q u i)
  | .inr j => u j

theorem pair_zero (q : ℂ) (x u : G → R) :
    total (fun e => primal q x e * opposite q u e) = 0 := by
  have eqn : (∑ i : G, x i * dual q u i) = ∑ j : G, fwd q x j * u j := by
    simp only [dual,fwd,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp only [phase]; ring
  simp only [total,primal,opposite,mul_neg,Finset.sum_neg_distrib,eqn,neg_add_cancel]

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem primal_map (p : R →ₐ[ℂ] S) (q : ℂ) (x : G → R) (e : Label) :
    p (primal q x e) = primal q (fun i => p (x i)) e := by
  rcases e with i | j
  · rfl
  · rw [primal,primal,fwd,fwd,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,p.commutes]

theorem opposite_map (p : R →ₐ[ℂ] S) (q : ℂ) (u : G → R) (e : Label) :
    p (opposite q u e) = opposite q (fun i => p (u i)) e := by
  rcases e with i | j
  · rw [opposite,opposite,map_neg,dual,dual,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,p.commutes]
  · rfl

/-- Scalar embedding of the complex numbers into the target algebra. -/
@[expose] def embed (R : Type) [CommRing R] [Algebra ℂ R] : ℂ →ₐ[ℂ] R where
  toFun := algebraMap ℂ R
  map_zero' := map_zero (algebraMap ℂ R)
  map_one' := map_one (algebraMap ℂ R)
  map_add' := map_add (algebraMap ℂ R)
  map_mul' := map_mul (algebraMap ℂ R)
  commutes' _ := rfl

theorem time_test (q : ℂ) (u : G → R) (v : G → ℂ) :
    total (fun e => algebraMap ℂ R (primal q v e) * opposite q u e) = 0 := by
  change total (fun e => embed R (primal q v e) * opposite q u e) = 0
  simp only [primal_map]
  exact pair_zero q _ u

theorem dual_test (q : ℂ) (x : G → R) (v : G → ℂ) :
    total (fun e => algebraMap ℂ R (opposite q v e) * primal q x e) = 0 := by
  change total (fun e => embed R (opposite q v e) * primal q x e) = 0
  have turn (e : Label) :
      embed R (opposite q v e) * primal q x e =
        primal q x e * opposite q (fun j => embed R (v j)) e := by
    rw [opposite_map,mul_comm]
  simp only [turn]
  exact pair_zero q x _

theorem both_laws (q : ℂ) (p : R →ₐ[ℂ] ℂ) (r : R) (reg : ∀ t, r*t = 0 → t = 0)
    (x u : G → R) (W : Label → R)
    (rows : ∀ e, primal q x e * opposite q u e = r * W e)
    (sign : ∀ e, p (W e) = cost e) :
    Law (primal q) (fun i => p (x i)) ∧ Law (opposite q) (fun j => p (u j)) := by
  constructor
  · exact laws p r reg _ _ W rows sign (primal q) _ (primal_map p q x) (time_test q u)
  · have rev (e : Label) : opposite q u e * primal q x e = r * W e := by
      rw [mul_comm,rows]
    exact laws p r reg _ _ W rev sign (opposite q) _ (opposite_map p q u) (dual_test q x)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support
end
