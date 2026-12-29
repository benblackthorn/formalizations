module

public import Cyc22PlanePrincipal

/-! Both actual signs at their original keys and the common omitted frequency. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Polynomial

theorem palette {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    ∃ h s : F, (s = 1 ∨ s = -1) ∧ h ∉ keys V 0 ∪ keys V 1 ∧
      (∀ x ∈ keys V 0, (x - h) ^ 5 = -s) ∧
      (∀ x ∈ keys V 1, (x - h) ^ 5 = s) := by
  obtain ⟨_, hv, _, hd, _, _⟩ := details m
  obtain ⟨cp, cn⟩ := both_five m
  obtain ⟨h, hh⟩ := one_hole hv hd
  have nh : h ∉ keys V 0 ∪ keys V 1 := Finset.mem_compl.mp (by rw [hh]; simp)
  have st := key_sizes V
  have ht : (keys V 0 ∪ keys V 1).card = 10 := by omega
  obtain ⟨p, b, h₁, h₂, nz, pos, neg⟩ := original_fault m
  have hp : p.natDegree ≤ 5 := degree_cap h₁
  have hb : b.natDegree ≤ 2 := degree_cap h₂
  have hn := fifth_ne cp cn hp hb nz pos neg
  have e := five_product ht nh hp hb pos neg
  have a := forced_fifth hn hb e
  obtain ⟨s, hs, c⟩ := forced_constant a e
  have eval_p (x : F) : p.eval x = p.coeff 5 * (x - h) ^ 5 := by
    calc
      _ = (principal p h).eval x := congrArg (fun z : Polynomial F => z.eval x) a
      _ = _ := by simp only [principal, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  refine ⟨h, s, hs, nh, ?_, ?_⟩
  · intro x hx
    have r := pos x hx
    rw [eval_p, c, eval_C, ← mul_add] at r
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp r).resolve_left hn)
  · intro x hx
    have r := neg x hx
    rw [eval_p, c, eval_C, ← mul_sub] at r
    exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left hn)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
