module

public import Cyc22TwelveSingleSevenStamp
import Cyc22TwelvePairIndex

/-! At k=0 a genuine exception is exactly one sign reversal. At k≠0 the exceptional label is
  forced to be −k. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact
open Polynomial

/-- Three allowed words from a signed character, a single flip or a translation. -/
@[expose] def Alternatives (s : K → ℂ) : Prop :=
  ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
    ((∀ v : K, v ≠ 0 → s v = a * chi v) ∨
     (∃ t : K, t ≠ 0 ∧ ∀ v : K, v ≠ 0 → s v = if v = t then -a * chi v else a * chi v) ∨
     (∃ (k : K) (d : ℂ), k ≠ 0 ∧ (d = 1 ∨ d = -1) ∧
       ∀ v : K, v ≠ 0 → s v = if v = -k then d else a * chi (v+k)))

theorem other_pole {x y : ℂ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h : x ≠ y) : x = -y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact False.elim (h rfl)
  · exact (neg_neg _).symm
  · rfl
  · exact False.elim (h rfl)

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem classify (h : (U,V) ∈ branch q 7 0) (r : RowFrame U) (c : Hole V) :
    Alternatives (stamp r c) := by
  obtain ⟨A,B,hp⟩ := original_pencil h r c
  obtain ⟨k,e,he,hf,hk⟩ := pencil_factor hp
  let a := -(up e)
  have ha : a = 1 ∨ a = -1 := outer_sign he
  refine ⟨a,ha,?_⟩
  have hgeneric : ∀ v : K, v ≠ 0 → B.eval v ≠ 0 →
      stamp r c v = a * chi (v+k) := fun _ hv hb => read_sign hp he hf hv hb
  by_cases hz : k = 0
  · have ho (v : K) (hv : v ≠ 0) (hb : B.eval v ≠ 0) :
        stamp r c v = a * chi v := by simpa only [hz,add_zero] using hgeneric v hv hb
    by_cases good : ∀ v : K, v ≠ 0 → stamp r c v = a * chi v
    · exact .inl good
    obtain ⟨t,ht⟩ := not_forall.mp good
    obtain ⟨ht0,hbad⟩ := not_imp.mp ht
    have hbt : B.eval t = 0 := Classical.byContradiction fun hn => hbad (ho t ht0 hn)
    refine .inr (.inl ⟨t,ht0,?_⟩)
    intro v hv
    by_cases heq : v = t
    · subst v
      rw [ite_eq_left rfl, neg_mul]
      exact other_pole (polar r c t) (DoubleIndex.product_sign ha (chi_sign ht0)) hbad
    · rw [ite_eq_right heq]
      exact ho v hv (fun hb => heq (short_unique hp hb hbt))
  · refine .inr (.inr ⟨k,stamp r c (-k),hz,polar r c _,?_⟩)
    intro v hv
    by_cases heq : v = -k
    · rw [ite_eq_left heq, heq]
    · rw [ite_eq_right heq]
      exact hgeneric v hv (fun hb => heq (short_unique hp hb (hk hz)))

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
