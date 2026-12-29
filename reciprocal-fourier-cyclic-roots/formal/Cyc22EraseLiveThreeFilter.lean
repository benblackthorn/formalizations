module

public import Cyc22EraseLiveThreeDigits

public section

/- Necessary sixth and seventh moments on the original signed stroke.
   Only field cancellation; no converse from the reduction. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Sum of products of the two dyad quadratics. -/
@[expose] def rho (p r : Dyad) (M : Finset Axis) : Axis := ∑ x ∈ M, prod p x * prod r x
/-- First moment of the product of the two dyad quadratics. -/
@[expose] def slope (p r : Dyad) (M : Finset Axis) : Axis := ∑ x ∈ M, x * prod p x * prod r x

variable {p r : Dyad} {t s : Triad} {M : Finset Axis}

theorem vanishes (h : flat (stroke p r t s M)) (k : ℕ) (z : (∑ x : Axis, x^k) = 0) :
    (∑ x ∈ M, m k (times (Triple.keyWave p t x) (Triple.keyWave (reverse r) s (-x)))) = 0 := by
  have e := flatten k _ h z
  have a : ((11 : ℤ) : Axis) = 0 := by decide
  have b : ((2 : ℤ) : Axis) ≠ 0 := by decide
  simp only [stroke,minus,factor,a,zero_mul,sub_zero,merge] at e
  exact (mul_eq_zero.mp e).resolve_left b

theorem constant (h : flat (stroke p r t s M))
    (np : p.1 ≠ p.2) (nr : r.1 ≠ r.2) (st : Separate t) (ss : Separate s) :
    rho p r M = 0 := by
  have z := vanishes h 6 (by decide)
  have a : (-180:Axis)*gain p t*gain r s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (gain_ne np st)) (gain_ne nr ss)
  apply mul_left_cancel₀ a
  rw [mul_zero,← z,rho,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [sixth (low _ _ _) (low _ _ _),cubic p t,negative3]
  ring

theorem linear (h : flat (stroke p r t s M))
    (np : p.1 ≠ p.2) (nr : r.1 ≠ r.2) (st : Separate t) (ss : Separate s) :
    slope p r M = 0 ∨ mass t = mass s := by
  have z := vanishes h 7 (by decide)
  have u := constant h np nr st ss
  have a : (420:Axis)*gain p t*gain r s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (gain_ne np st)) (gain_ne nr ss)
  have e : (420:Axis)*gain p t*gain r s *
      (slope p r M * (mass s-mass t) +
       rho p r M * ((r.1+r.2)*mass s - (p.1+p.2)*mass t)) = 0 := by
    rw [← z,slope,rho,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [seventh (low _ _ _) (low _ _ _),cubic p t,fourth p t,negative3,negative4]
    ring
  rw [u,zero_mul,add_zero] at e
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left a) with r|r
  · exact Or.inl r
  exact Or.inr (sub_eq_zero.mp r).symm

theorem pair_nonzero {x : Axis} (out : x ∉ Triple.pair p) : prod p x ≠ 0 := by
  have a : x ≠ p.1 := fun e => out (by rw [e]; simp [Triple.pair])
  have b : x ≠ p.2 := fun e => out (by rw [e]; simp [Triple.pair])
  exact mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)

theorem tilt (mp : Disjoint (Triple.pair p) M) (mr : Disjoint (Triple.pair r) M)
    (two : M.card = 2) (zero : rho p r M = 0) : slope p r M ≠ 0 := by
  obtain ⟨d,ne,e⟩ := picked_pair M two
  have f : d.1 ∈ M := by rw [e]; simp [Triple.pair]
  have a := pair_nonzero (x := d.1) (p := p) (fun bad => Finset.disjoint_left.mp mp bad f)
  have b := pair_nonzero (x := d.1) (p := r) (fun bad => Finset.disjoint_left.mp mr bad f)
  have g : d.1 ∉ ({d.2} : Finset Axis) := by simp [ne]
  rw [rho,e,Triple.pair,Finset.sum_insert g,Finset.sum_singleton] at zero
  rw [slope,e,Triple.pair,Finset.sum_insert g,Finset.sum_singleton]
  have nz := mul_ne_zero (sub_ne_zero.mpr ne) (mul_ne_zero a b)
  intro bad
  apply nz
  calc
    _ = (d.1*prod p d.1*prod r d.1 + d.2*prod p d.2*prod r d.2) -
        d.2*(prod p d.1*prod r d.1 + prod p d.2*prod r d.2) := by ring
    _ = 0 := by rw [bad,zero]; ring

/-- Zero total weight with equal masses or a three-key set of zero first moment. -/
@[expose] def Pass (r : Dyad) (M : Finset Axis) (y : Axis) (s : Triad) : Prop :=
  rho P r M = 0 ∧
    (mass (I y) = mass s ∨ (M.card = 3 ∧ slope P r M = 0))

theorem physical {y : Axis} (l : Legal r M y s)
    (h : flat (stroke P r (I y) s M)) : Pass r M y s := by
  have e := constant h (show P.1 ≠ P.2 by decide) l.distinct l.first l.last
  refine ⟨e,?_⟩
  rcases linear h (show P.1 ≠ P.2 by decide) l.distinct l.first l.last with m|m
  · rcases l.cards with u|u
    · exact (tilt l.pm l.qm u e m).elim
    exact Or.inr ⟨u,m⟩
  exact Or.inl m

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
