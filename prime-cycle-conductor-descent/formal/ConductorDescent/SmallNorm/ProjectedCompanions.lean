module

public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.SmallNorm.SevenRows
public import ConductorDescent.SmallNorm.PuncturedCycles
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.SmallNorm.SeventhProjection
import ConductorDescent.SmallNorm.SingleTail

/-!
# Projecting literal and punctured companions

In a literal companion the extra full blocks vanish after projection at
a different prime. When the power is coprime to the length of a punctured
block, the sum is minus the power of the missing letter. Either rule retains the squared modulus
when the projecting prime also differs from seven.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k p q : ℕ} {X Y C : Multiset ℂ} {z : ℂ} {S : Finset (Fin 7)}

theorem puncture_sum (pp : p.Prime) (z : ℂ) : (puncture p z).sum = -z := by
  have h := cycle_sum pp z
  rw [← recover_puncture pp, Multiset.sum_cons] at h
  exact eq_neg_of_add_eq_zero_right h

theorem puncture_power (pp : p.Prime) (pd : p ∣ k) (hz : z ∈ roots k) (cop : q.Coprime p) :
    ((puncture p z).map (· ^ q)).sum = -(z ^ q) := by
  have h := off_block pp pd hz cop
  rw [← recover_puncture pp, Multiset.map_cons, Multiset.sum_cons] at h
  exact eq_neg_of_add_eq_zero_right h

theorem punctures_sum (pp : p.Prime) (C : Multiset ℂ) : (punctures p C).sum = -C.sum := by
  induction C using Multiset.induction_on with
  | empty => simp [punctures]
  | cons z C ih =>
    rw [punctures_cons, Multiset.sum_add, puncture_sum pp, ih, Multiset.sum_cons, neg_add]

theorem punctures_power (pp : p.Prime) (pd : p ∣ k) (legal : AllLetters k C)
    (cop : q.Coprime p) :
    ((punctures p C).map (· ^ q)).sum = -(C.map (· ^ q)).sum := by
  induction C using Multiset.induction_on with
  | empty => simp [punctures]
  | cons z C ih =>
    rw [punctures_cons, Multiset.map_add, Multiset.sum_add,
      puncture_power pp pd (legal _ (Multiset.mem_cons_self _ _)) cop,
      ih (fun w hw => legal _ (Multiset.mem_cons_of_mem hw)), Multiset.map_cons,
      Multiset.sum_cons, neg_add]

theorem literal_power (qp : q.Prime) (ne : q ≠ 7) (eq : X = seventhBag S + Y)
    (cyc : Cycles k Y) (van : (Y.map (· ^ q)).sum = 0) (two : X.sum * star X.sum = 2) :
    (X.map (· ^ q)).sum * star (X.map (· ^ q)).sum = 2 := by
  rw [eq, Multiset.sum_add, cycles_zero cyc, add_zero] at two
  rw [eq, Multiset.map_add, Multiset.sum_add, van, add_zero]
  exact projected_seventh qp ne two

theorem missing_power (qp : q.Prime) (ne : q ≠ 7)
    (eq : X.sum = -(seventhBag S).sum)
    (power : (X.map (· ^ q)).sum = -((seventhBag S).map (· ^ q)).sum)
    (two : X.sum * star X.sum = 2) :
    (X.map (· ^ q)).sum * star (X.map (· ^ q)).sum = 2 := by
  rw [eq, star_neg, neg_mul_neg] at two
  rw [power, star_neg, neg_mul_neg]
  exact projected_seventh qp ne two

theorem Two.cycles {r : ℕ} (h : Two k p r Y) (pp : p.Prime) (rp : r.Prime) :
    Cycles k Y := by
  obtain ⟨pd, rd, a, ha, b, hb, eq⟩ := h
  rw [eq]
  simpa only [add_zero] using Cycles.cons p a pp pd ha (Cycles.cons r b rp rd hb Cycles.nil)

theorem Three.cycles {r s : ℕ} (h : Three k p r s Y) (pp : p.Prime) (rp : r.Prime)
    (sp : s.Prime) : Cycles k Y := by
  obtain ⟨pd, a, ha, Z, tail, eq⟩ := h
  rw [eq]
  exact .cons p a pp pd ha (tail.cycles rp sp)

theorem Two.vanish {r : ℕ} (h : Two k p r Y) (pp : p.Prime) (rp : r.Prime)
    (pc : q.Coprime p) (rc : q.Coprime r) : (Y.map (· ^ q)).sum = 0 := by
  obtain ⟨pd, rd, a, ha, b, hb, eq⟩ := h
  rw [eq, Multiset.map_add, Multiset.sum_add, off_block pp pd ha pc, off_block rp rd hb rc,
    add_zero]

theorem Three.vanish {r s : ℕ} (h : Three k p r s Y) (pp : p.Prime) (rp : r.Prime)
    (sp : s.Prime) (pc : q.Coprime p) (rc : q.Coprime r) (sc : q.Coprime s) :
    (Y.map (· ^ q)).sum = 0 := by
  obtain ⟨pd, a, ha, Z, tail, eq⟩ := h
  rw [eq, Multiset.map_add, Multiset.sum_add, off_block pp pd ha pc, tail.vanish rp sp rc sc,
    add_zero]

end ConductorDescent.SmallNorm
