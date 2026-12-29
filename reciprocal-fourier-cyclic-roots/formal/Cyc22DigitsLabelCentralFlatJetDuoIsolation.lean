module

public import Cyc22DigitsLabelCentralFlatJetDuoScalar

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

variable {g : Slope} {x a b : F}

/-- The other two roots are chosen on the same support. -/
theorem companions (hc : N.card = 3) (hx : x ∈ N) :
    ∃ a b, a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ N = {x,a,b} := by
  have hh : (N.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx,hc]
  obtain ⟨a,b,he,hs⟩ := Finset.card_eq_two.mp hh
  have hn : x ∉ ({a,b} : Keys) := by rw [← hs]; exact Finset.notMem_erase _ _
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  exact ⟨a,b,he,hn.1,hn.2,by rw [← hs,Finset.insert_erase hx]⟩

theorem isolate_value (h k : F) (f : F → F)
    (hp : N = {x,a,b}) :
    residue N h k (fun z => f z*((z-a)*(z-b))) =
      fourRoot 1 (-1) h k x * (f x*((x-a)*(x-b))) := by
  rw [residue,Finset.sum_eq_single_of_mem x (by rw [hp]; simp)]
  intro r hr hn
  simp only [hp,Finset.mem_insert,Finset.mem_singleton,hn,false_or] at hr
  rcases hr with rfl|rfl <;> simp

theorem Slope.Exact.first (e : g.Exact N h k) (m : Duo 1 (-1) h k N)
    (hc : N.card = 3) : raw N h k 1 ≠ 0 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < N.card by rw [hc]; decide)
  obtain ⟨a,b,_,ha,hb,hp⟩ := companions hc hx
  have he := isolate_value h k (fun _ => 1) hp
  simp only [one_mul,e.quadratic] at he
  intro hz
  rw [hz,mul_zero] at he
  exact (mul_ne_zero (m.weight hx)
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))) he.symm

theorem Slope.Exact.isolate (e : g.Exact N h k) (hc : N.card = 3)
    (m : Duo 1 (-1) h k N) (hx : x ∈ N) :
    g.det = g.pol x * (x+g.beta-∑ a ∈ N, a) ∧ (g.det = 0 → g.pol x = 0) := by
  obtain ⟨a,b,hab,ha,hb,hp⟩ := companions hc hx
  have he := isolate_value h k (fun _ => 1) hp
  simp only [one_mul,e.quadratic] at he
  have hf := isolate_value h k g.pol hp
  rw [e.hankel] at hf
  constructor
  · apply mul_right_cancel₀ (e.first m hc)
    have hs : (∑ z ∈ N, z) = x+(a+b) := by
      rw [hp,Finset.sum_insert (by simp [ha,hb]),Finset.sum_pair hab]
    rw [hf,hs,show x+g.beta-(x+(a+b)) = g.beta-a-b by ring,
      mul_assoc (g.pol x),he]
    ring
  intro hz
  rw [hz,zero_mul] at hf
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_left (m.weight hx))).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb))

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
