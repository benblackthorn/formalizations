module

public import ConductorDescent.Applications.TripleSymmetry

/-!
# The middle and extreme counts determine the two directed bins

A step of d comes from plus to middle or middle to minus.
Balance reverses the first transition. The resulting count
is the overlap of the middle with its complement. A step
of twice d goes between the extremes.
-/

public section

namespace ConductorDescent.Triples

variable {u : ResidueWord} {d : ZMod 5} {M E F : Part}

private theorem step : ∀ d a b : ZMod 5, d ≠ 0 → Arc d a → Arc d b →
    bin d a b =
      (if a = d then 1 else 0) * (if b = 0 then 1 else 0) +
      (if a = 0 then 1 else 0) * (if b = -d then 1 else 0) := by decide

private theorem double : ∀ d a b : ZMod 5, d ≠ 0 → Arc d a → Arc d b →
    bin (2 * d) a b = (if a = d then 1 else 0) * (if b = -d then 1 else 0) := by decide

private theorem reverse : ∀ d a b : ZMod 5, d ≠ 0 → Arc d a → Arc d b →
    bin (-(2 * d)) a b = (if a = -d then 1 else 0) * (if b = d then 1 else 0) := by decide

private theorem count_step (h : Inside u d) (hd : d ≠ 0) (t : ZMod 29) :
    transitions u (Multiplicative.ofAdd t) (bin d) =
      edge (places u d) (places u 0) t + edge (places u 0) (places u (-d)) t := by
  rw [transitions, places_edge, places_edge, cross, cross, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => step d _ _ hd (h x) (h _)

private theorem count_double (h : Inside u d) (hd : d ≠ 0) (t : ZMod 29) :
    transitions u (Multiplicative.ofAdd t) (bin (2 * d)) =
      edge (places u d) (places u (-d)) t := by
  rw [transitions, places_edge, cross]
  exact Finset.sum_congr rfl fun x _ => double d _ _ hd (h x) (h _)

private theorem count_reverse (h : Inside u d) (hd : d ≠ 0) (t : ZMod 29) :
    transitions u (Multiplicative.ofAdd t) (bin (-(2 * d))) =
      edge (places u (-d)) (places u d) t := by
  rw [transitions, places_edge, cross]
  exact Finset.sum_congr rfl fun x _ => reverse d _ _ hd (h x) (h _)

private theorem middle (h : Shape M E F) (hb : Balanced E F) (t : ZMod 29) :
    edge M Mᶜ t = edge E M t + edge M F t := by
  have hc (x) : ink Mᶜ x = ink E x + ink F x := by
    rcases h.cover x with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
      simp [ink, hx, hy, hz]
  rw [← (h.edges hb).1 t]
  simp only [edge, hc, mul_add, Finset.sum_add_distrib]

theorem recorded (h : Inside u d) (hd : d ≠ 0) (hf : Filled u d)
    (hc : Congruent u) (hb : Balanced (places u d) (places u (-d))) :
    ∃ X : Record, Admits X.1.1 X.1.2 ∧ X.2 < 3 ∧
      ∀ t, measure X true t = transitions u (Multiplicative.ofAdd t) (bin d) ∧
        measure X false t = transitions u (Multiplicative.ofAdd t) (bin (2 * d)) ∧
        measure X false t = transitions u (Multiplicative.ofAdd t) (bin (-(2 * d))) := by
  have hs := hf.shape h hc hd
  obtain ⟨X, ha, hr, h₁, h₂, h₃⟩ := hs.record hb
  refine ⟨X, ha, hr, fun t => ?_⟩
  simp only [measure, ite_true, Bool.false_eq_true, ite_false, h₁, h₂, h₃]
  rw [middle hs hb, count_step h hd, count_double h hd, count_reverse h hd, hb t]
  exact ⟨rfl, rfl, rfl⟩

end ConductorDescent.Triples
