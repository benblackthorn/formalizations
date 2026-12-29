module

public import Cyc22PaleyBandSevenSingleCircuit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Complex-valued functions on the specified residue set. -/
abbrev Voice (S : Keys) := ↥S → ℂ

/-- Extension of a function by zero outside its key set. -/
@[expose] def prolong (S : Keys) (c : Voice S) : Signal :=
  fun x => if hx : x ∈ S then c ⟨x,hx⟩ else 0

theorem prolong_within (S : Keys) (c : Voice S) : Within S (prolong S c) := by
  intro x hx
  by_contra h
  exact hx (dite_eq_right h)

theorem within_ft (q : C22ProjectiveRoot) {S : Keys} {A : Signal}
    (h : Within S A) (t : F) :
    ft q A t = ∑ x ∈ S, A x * capWave q (t*x) := by
  rw [ft_wave]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  have hz : A x = 0 := by
    by_contra he
    exact hx (h x he)
  rw [hz,zero_mul]

/-- Linear Fourier map on signals extended by zero and restricted to chosen frequencies. -/
@[expose] def waveMap (q : C22ProjectiveRoot) (S T : Keys) :
    Voice S →ₗ[ℂ] Voice T where
  toFun c t := ft q (prolong S c) t.val
  map_add' a b := by
    have he : prolong S (a+b) = prolong S a + prolong S b := by
      funext x
      by_cases hx : x ∈ S <;> simp [prolong,hx]
    funext t
    exact congrFun ((congrArg (ft q) he).trans (ft_add q _ _)) t.val
  map_smul' r c := by
    funext t
    change ft q (prolong S (r • c)) t.val = r * ft q (prolong S c) t.val
    rw [within_ft q (prolong_within S _),within_ft q (prolong_within S _),Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [prolong,dite_eq_left hx,Pi.smul_apply,smul_eq_mul,mul_assoc]

/-- No hypothesis of generic invertibility: the prime support cut
proves injectivity on these very finite sets, including empty ones. -/
theorem interpolate (q : C22ProjectiveRoot) {S T : Keys}
    (h : S.card = T.card) (g : Signal) :
    ∃ A : Signal, Within S A ∧ ∀ t ∈ T, ft q A t = g t := by
  have hd : Module.finrank ℂ (Voice S) = Module.finrank ℂ (Voice T) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe,h]
  have hi : Function.Injective (waveMap q S T) := by
    intro a b he
    have hz : waveMap q S T (a-b) = 0 := by rw [map_sub,he,sub_self]
    have hv : prolong S (a-b) = 0 := by
      refine prime_cut (q := q) (C := T) (prolong_within S _) ?_ h.le
      exact fun x hx => congrFun hz ⟨x,hx⟩
    apply sub_eq_zero.mp
    funext x
    simpa only [prolong,dite_eq_left x.property,Pi.zero_apply] using congrFun hv x.val
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  obtain ⟨c,hc⟩ := hs (fun t : ↥T => g t.val)
  exact ⟨_,prolong_within S c,fun t ht => congrFun hc ⟨t,ht⟩⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
