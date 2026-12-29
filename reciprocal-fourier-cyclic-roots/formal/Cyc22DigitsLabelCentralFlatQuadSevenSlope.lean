module

public import Cyc22DigitsLabelCentralFlatQuadSevenBranches

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {Y T D J E Z : Keys} {h x : F} {q : C22ProjectiveRoot} {A B : Signal}

theorem linear_shift (hx : x ∉ E) (Z : Keys) :
    shift (insert x E) Z = shift E Z + x*(6*total Z-8*total E) := by
  unfold shift spread total second
  rw [Finset.sum_insert hx,Finset.sum_insert hx]
  ring

/-- The row law with its branch determined only by D and J. -/
abbrev Law (a : F) (X Z : Keys) :=
  (a = 0 → shift X Z = 0) ∧ (a ≠ 0 → total X = total Z)

theorem Law.flip {a : F} (h : Law a E Z) : Law a Z E := by
  refine ⟨?_,fun h' => (h.2 h').symm⟩
  intro hz
  rw [shift_swap,h.1 hz]

theorem two_rows {a : F} (hx : x ∉ E) (hh : h ∉ E) (hx' : x ≠ h)
    (px : Law a (insert x E) Z) (ph : Law a (insert h E) Z) :
    a = 0 ∧ total Z = 5*total E ∧ shift E Z = 0 := by
  have ha : a = 0 := by
    by_contra hn
    have e := (px.2 hn).trans (ph.2 hn).symm
    unfold total at e
    rw [Finset.sum_insert hx,Finset.sum_insert hh] at e
    exact hx' (add_right_cancel e)
  have px' := px.1 ha
  have ph' := ph.1 ha
  rw [linear_shift hx] at px'
  rw [linear_shift hh] at ph'
  have he : 6*total Z-8*total E = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx')
    rw [mul_zero]
    calc
      _ = (shift E Z + x*(6*total Z-8*total E)) -
          (shift E Z + h*(6*total Z-8*total E)) := by ring
      _ = 0 := by rw [px',ph',sub_zero]
  have hs : total Z = 5*total E := by
    apply mul_left_cancel₀ (by decide : (6:F) ≠ 0)
    apply sub_eq_zero.mp
    calc
      _ = 6*total Z-8*total E-22*total E := by ring
      _ = 0 := by rw [he,show (22:F)=0 by decide,zero_mul,sub_zero]
  rw [he,mul_zero,add_zero] at px'
  exact ⟨ha,hs,px'⟩

theorem majority_law (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) (hh : h ∉ T) (hz : A h = 0)
    (hx : x ∈ T) : total Y = 5*(total T-x) := by
  have hx' : x ∉ T.erase x := Finset.notMem_erase _ _
  have hh' : h ∉ T.erase x := fun e => hh (Finset.mem_of_mem_erase e)
  have neq : x ≠ h := fun e => hh (e ▸ hx)
  have wx : Law (bracket D J id) (insert x (T.erase x)) Y := by
    have ht : insert x (T.erase x) = T := Finset.insert_erase hx
    rw [ht]
    exact Law.flip (branch jet f ⟨A,B,w⟩)
  have ft : Frame Y (exchange T x h) D J :=
    ⟨f.y,(moved_card hx hh).trans f.t,f.d,f.j,f.lo,f.hi⟩
  have wt : ChannelsAt q (exchange T x h)ᶜ Y Dᶜ J A B := by
    refine ⟨?_,w.right,w.plus,w.minus,w.nontrivial⟩
    intro i hi
    apply Finset.mem_compl.mpr
    intro he
    rcases Finset.mem_insert.mp he with eq|he'
    · exact hi (eq.symm ▸ hz)
    exact Finset.mem_compl.mp (w.left i hi) (Finset.mem_of_mem_erase he')
  have wh : Law (bracket D J id) (insert h (T.erase x)) Y :=
    Law.flip (branch jet ft ⟨A,B,wt⟩)
  have hs := (two_rows hx' hh' neq wx wh).2.1
  have et : total T = x+total (T.erase x) :=
    (Finset.add_sum_erase _ (fun a : F => a) hx).symm
  rw [hs,et]
  ring

theorem majority_read (jet : Jets q) (f : Frame Y T D J)
    (w : ChannelsAt q Tᶜ Y Dᶜ J A B) : live A = Tᶜ := by
  ext h
  rw [live_mem]
  refine ⟨w.left h,?_⟩
  intro he hz
  have hh := Finset.mem_compl.mp he
  have ht := f.t
  obtain ⟨x,y,hx,hy,hn⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < T.card)
  have gap := (majority_law jet f w hh hz hx).symm.trans (majority_law jet f w hh hz hy)
  have e := mul_left_cancel₀ (by decide : (5:F) ≠ 0) gap
  apply hn
  calc
    _ = total T - (total T-x) := by ring
    _ = total T - (total T-y) := by rw [e]
    _ = _ := by ring

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
