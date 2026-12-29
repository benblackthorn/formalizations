module

public import Cyc22ZeroRepeatSkewNormalizeColumns
public import Cyc22ZeroRepeatFrameMoments

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Constancy of the root value on a prescribed subset. -/
@[expose] def constantRemainderOn (C N : Finset K) : Prop :=
  ∃ v : K, ∀ x ∈ N,keyRootValue C x = v

/-- Exactly six normalized C types and twenty complement triples each.
The constant branch is the opposite-coset triple part of P only. -/
theorem normalized_constant_column_cut (t : Fin 6) :
    ∀ B : ↥((centeredColumnChart t)ᶜ.powersetCard 3),
      constantRemainderOn (centeredColumnChart t) B.val ↔
        t = 5 ∧ B.val ⊆ ({2,6,7,8,10} : Finset K) := by
  unfold constantRemainderOn
  fin_cases t <;> decide

private theorem scalar_column_chart_card (k : Fin 6) : (centeredColumnChart k).card = 5 := by
  fin_cases k <;> decide

private theorem affine_level (o m s : K) (hm : m ≠ 0) :
    (level 0 s).image (fun x => o+m*x) = level o (m^5*s) := by
  ext t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    have sign : x^5 = s := by simpa using level_iff.mp hx
    apply level_iff.mpr
    rw [show o+m*x-o=m*x by ring,mul_pow,sign]
  · intro ht
    let x := (t-o)/m
    have eq : o+m*x=t := by dsimp [x]; field_simp [hm]; ring
    have xpow : x^5 = s := by
      apply mul_left_cancel₀ (pow_ne_zero 5 hm)
      rw [← mul_pow,show m*x=t-o by dsimp [x]; field_simp [hm]]
      exact level_iff.mp ht
    exact Finset.mem_image.mpr ⟨x,level_iff.mpr (by simpa using xpow),eq⟩

/-- Structural same-physical-majority equivalence. It is independent of
positivity, rank, and any chosen Fourier root. -/
theorem original_constant_remainder_iff_columns {V : Shore}
    (beta : Fin 2)
    (hC : (keys V beta).card = 5) (hN : (keys V (opp beta)).card = 3)
    (sep : Disjoint (keys V beta) (keys V (opp beta))) :
    constantRemainderOn (keys V beta) (keys V (opp beta)) ↔ V ∈ ConstantColumns.columns := by
  let C := keys V beta
  let N := keys V (opp beta)
  constructor
  · rintro ⟨v,constant⟩
    obtain ⟨k,m,B,hm,sub,Cread,Nread⟩ := normalize_original_column_pair C N hC hN sep
    let A := centeredColumnChart k
    let o := originalColumnMean C
    have A5 : A.card = 5 := scalar_column_chart_card k
    have cn : constantRemainderOn A B := by
      refine ⟨v/m^5,?_⟩
      intro x hx
      have n : o+m*x ∈ N := by rw [Nread]; exact Finset.mem_image_of_mem _ hx
      have equation := affine_key_product A m o x hm
      rw [← Cread,A5,constant (o+m*x) n] at equation
      apply (eq_div_iff (pow_ne_zero 5 hm)).mpr
      rw [mul_comm]
      exact equation.symm
    obtain ⟨kk,shape⟩ := (normalized_constant_column_cut k ⟨B,sub⟩).mp cn
    have core : A = level 0 1 := by unfold A; rw [kk]; decide
    have anti : B ⊆ level 0 (-1) := by
      rw [show level 0 (-1) = ({2,6,7,8,10} : Finset K) by decide]
      exact shape
    have sign : m^5 = 1 ∨ m^5 = -1 :=
      (by decide : ∀ m : K, m ≠ 0 → m^5=1 ∨ m^5= -1) m hm
    apply ConstantColumns.mem_columns.mpr
    refine ⟨beta,o,m^5,sign,?_ ,?_,hN⟩
    · change C = _
      rw [Cread]
      change A.image (fun x => o+m*x) = level o (m^5)
      rw [core,affine_level o m 1 hm,mul_one]
    · intro x hx
      change x ∈ N at hx
      rw [Nread] at hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      have e : o+m*u ∈ (level 0 (-1)).image (fun x => o+m*x) :=
        Finset.mem_image_of_mem _ (anti hu)
      simpa only [affine_level o m (-1) hm,mul_neg_one] using e
  · intro col
    let w := originalOppositeFrame col
    obtain ⟨matchBeta,sign,subset⟩ := frame_matches_positive_columns col beta hC
    refine ⟨-2*w.eps,?_⟩
    intro x hx
    rw [matchBeta,w.major,shifted_level_product _ _ _ sign,level_iff.mp (subset x hx)]
    ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
