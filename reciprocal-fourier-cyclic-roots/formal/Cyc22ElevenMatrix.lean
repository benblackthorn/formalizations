module

public import Cyc22ElevenDivided
public import Cyc22ElevenReduction

public section

/- Rows are Newton remainders, columns keep the input labels.
   The arbitrary row enumeration is used only to type a square matrix. -/
noncomputable section
namespace Cyc22.Prime11
open scoped BigOperators Classical

open Polynomial
variable {T : Type} [Fintype T] [DecidableEq T]

/-- Matrix of divided powers at selected nodes and exponents. -/
@[expose] def jet (p : ℕ → ℤ[X]) (j : T → ℕ) (d : T ≃ Fin (Fintype.card T)) :
    Matrix T T ℤ[X] :=
  Matrix.of fun i t => divPower p (j t) (d i).val (p (d i).val)

theorem component (p : ℕ → ℤ[X]) (hp : ∀ i, residue (p i) = 1)
    (j : T → ℕ) (d : T ≃ Fin (Fintype.card T)) (i t : T) :
    (residue.mapMatrix (jet p j d)) i t = ((j t).choose (d i).val : F) :=
  reduced p residue.toRingHom hp (j t) (d i).val (p (d i).val) (hp _)

theorem residue_inj (p : ℕ → ℤ[X]) (hp : ∀ i, residue (p i) = 1)
    (j : T → ℕ) (hj : Function.Injective (fun i => (j i : F)))
    (d : T ≃ Fin (Fintype.card T)) :
    Function.Injective (residue.mapMatrix (jet p j d)).mulVec := by
  intro a b he
  have hm : ∀ k < (Finset.univ : Finset T).card,
      (∑ t : T, ((j t).choose k : F) * (a t - b t)) = 0 := by
    intro k hk
    have hk' : k < Fintype.card T := by simpa only [Finset.card_univ] using hk
    let i := d.symm ⟨k,hk'⟩
    have hi : (d i).val = k := by simp only [i,Equiv.apply_symm_apply]
    have hr := congrFun he i
    change (∑ t : T, (residue.mapMatrix (jet p j d)) i t * a t) =
      (∑ t : T, (residue.mapMatrix (jet p j d)) i t * b t) at hr
    simp only [component p hp j d,hi] at hr
    simp only [mul_sub,Finset.sum_sub_distrib,hr,sub_self]
  funext t
  exact sub_eq_zero.mp (pascal j hj Finset.univ (fun i => a i - b i) hm t (Finset.mem_univ _))

theorem jet_inj {ω : ℂ} (hw : IsPrimitiveRoot ω 11)
    (p : ℕ → ℤ[X]) (hp : ∀ i, residue (p i) = 1)
    (j : T → ℕ) (hj : Function.Injective (fun i => (j i : F)))
    (d : T ≃ Fin (Fintype.card T)) :
    Function.Injective ((liftAt ω).mapMatrix (jet p j d)).mulVec :=
  lift_injective hw (jet p j d) (residue_inj p hp j hj d)

end Cyc22.Prime11
end
