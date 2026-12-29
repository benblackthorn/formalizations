module

public import Cyc22ElevenRows
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/- A labelled primitive-eleven square: both addresses are injections,
   not subsets sampled up to a symmetry. -/
noncomputable section
namespace Cyc22.Prime11
open scoped BigOperators Classical

open Polynomial

/-- Polynomial nodes from eleven-residue exponents extended by one outside the list. -/
@[expose] def nodes {n : ℕ} (b : Fin n → Fin 11) (t : ℕ) : ℤ[X] :=
  if ht : t < n then X ^ (b ⟨t,ht⟩).val else 1

theorem nodes_reduce {n : ℕ} (b : Fin n → Fin 11) (t : ℕ) :
    residue (nodes b t) = 1 := by
  unfold nodes
  split <;> simp only [residue,map_pow,aeval_X,one_pow,map_one]

theorem nodes_lift {n : ℕ} (b : Fin n → Fin 11) (ω : ℂ) (t : ℕ) (ht : t < n) :
    liftAt ω (nodes b t) = ω ^ (b ⟨t,ht⟩).val := by
  simp only [nodes,dite_eq_left ht,liftAt,map_pow,aeval_X]

theorem nodes_sep {n : ℕ} (b : Fin n → Fin 11) (hb : Function.Injective b)
    {ω : ℂ} (hw : IsPrimitiveRoot ω 11) (k t : ℕ) (hk : k < t) (ht : t < n) :
    liftAt ω (nodes b t) ≠ liftAt ω (nodes b k) := by
  have hkn : k < n := lt_trans hk ht
  rw [nodes_lift b ω t ht,nodes_lift b ω k hkn]
  intro he
  have h : (⟨t,ht⟩ : Fin n) = ⟨k,hkn⟩ :=
    hb (Fin.ext (hw.pow_inj (b ⟨t,ht⟩).isLt (b ⟨k,hkn⟩).isLt he))
  exact (Nat.ne_of_lt hk) (congrArg Fin.val h).symm

private theorem cast_key : ∀ x : Fin 11, ((x.val : F)).val = x.val := by decide

theorem square_zero {T : Type} [Fintype T] [DecidableEq T]
    {ω : ℂ} (hw : IsPrimitiveRoot ω 11)
    (a : T → Fin 11) (ha : Function.Injective a)
    (b : Fin (Fintype.card T) → Fin 11) (hb : Function.Injective b)
    (v : T → ℂ) (h : ∀ i, (∑ x : T, (ω^(b i).val)^(a x).val * v x) = 0) :
    v = 0 := by
  have hj : Function.Injective (fun t => ((a t).val : F)) := by
    intro x y he
    apply ha
    apply Fin.ext
    exact (cast_key (a x)).symm.trans
      ((congrArg (fun i : F => i.val) he).trans (cast_key (a y)))
  apply coefficients_zero hw (nodes b) (nodes_reduce b) (nodes_sep b hb hw)
    (fun x => (a x).val) hj v
  intro t ht
  rw [zero_stage,nodes_lift b ω t ht]
  exact h ⟨t,ht⟩

end Cyc22.Prime11
end
