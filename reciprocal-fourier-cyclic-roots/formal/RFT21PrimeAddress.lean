module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Prime.Defs

public section

/- Realize the positive character table at one primitive root without
   an independent generator, nonvanishing-minor or rank assumption. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Prime
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem period (u : G) : Fintype.card G • u = 0 := by
  let e : G ≃ G := ⟨fun x => x+u,fun x => x-u,
    fun x => add_sub_cancel_right x u,fun x => sub_add_cancel x u⟩
  have perm : (∑ g : G, (g + u)) = ∑ g : G, g :=
    Fintype.sum_equiv e (fun x => x+u) (fun x => x) (fun _ => rfl)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] at perm
  exact add_left_cancel (perm.trans (add_zero _).symm)

theorem positive (hp : (Fintype.card G).Prime) :
    ∃ (ζ : ℂ) (a : AddChar G ℂ → ℕ) (b : G → ℕ),
      IsPrimitiveRoot ζ (Fintype.card G) ∧
      Function.Injective a ∧ (∀ χ, a χ < Fintype.card G) ∧
      Function.Injective (fun g => ζ^(b g)) ∧
      ∀ (χ : AddChar G ℂ) (g : G), χ g = ζ^(a χ * b g) := by
  let : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hp.one_lt
  let : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt hp.pos⟩
  obtain ⟨u,hu⟩ := exists_ne (0 : G)
  have detects : ∃ ψ : AddChar G ℂ, ψ u ≠ 1 := by
    by_contra no
    have all (ψ : AddChar G ℂ) : ψ u = 1 :=
      Classical.byContradiction fun h => no ⟨ψ,h⟩
    have zero := AddChar.sum_apply_eq_ite u
    rw [ite_eq_right hu] at zero
    have impossible : (Fintype.card G : ℂ) = 0 := by
      simpa only [all,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mul_one,AddChar.card_eq] using zero
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.pos)) impossible
  obtain ⟨ψ,hψ⟩ := detects
  have torsion (χ : AddChar G ℂ) : (χ u)^(Fintype.card G) = 1 := by
    rw [← χ.map_nsmul_eq_pow,period,χ.map_zero_eq_one]
  have order : orderOf (ψ u) = Fintype.card G :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (torsion ψ))).resolve_left
      (fun h => hψ (orderOf_eq_one_iff.mp h))
  let ζ := ψ u
  have root : IsPrimitiveRoot ζ (Fintype.card G) := by
    rw [← order]
    exact IsPrimitiveRoot.orderOf (ψ u)
  let read (i : Fin (Fintype.card G)) := i.val • u
  have inj : Function.Injective read := by
    intro i j h
    change i.val • u = j.val • u at h
    apply Fin.ext
    apply root.pow_inj i.isLt j.isLt
    change ψ u ^ i.val = ψ u ^ j.val
    rw [← ψ.map_nsmul_eq_pow,← ψ.map_nsmul_eq_pow,h]
  have onto := ((Fintype.bijective_iff_injective_and_card read).mpr
    ⟨inj,Fintype.card_fin _⟩).2
  let b (g : G) := (Classical.choose (onto g)).val
  have address (g : G) : b g • u = g := Classical.choose_spec (onto g)
  have bn : Function.Injective (fun g => ζ^(b g)) := by
    intro g h eq
    have val : b g = b h := root.pow_inj (Classical.choose (onto g)).isLt
      (Classical.choose (onto h)).isLt eq
    exact (address g).symm.trans ((congrArg (fun m : ℕ => m • u) val).trans (address h))
  have code (χ : AddChar G ℂ) := root.eq_pow_of_pow_eq_one (torsion χ)
  let a (χ : AddChar G ℂ) := Classical.choose (code χ)
  have size (χ : AddChar G ℂ) : a χ < Fintype.card G := (Classical.choose_spec (code χ)).1
  have exp (χ : AddChar G ℂ) : ζ^(a χ) = χ u := (Classical.choose_spec (code χ)).2
  have entry (χ : AddChar G ℂ) (g : G) : χ g = ζ^(a χ * b g) := by
    rw [pow_mul,exp,← χ.map_nsmul_eq_pow,address]
  refine ⟨ζ,a,b,root,?_,size,bn,entry⟩
  intro χ η h
  ext g
  rw [entry,entry,h]

end Prime
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
