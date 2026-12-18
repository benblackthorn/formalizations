module

public import ConductorDescent.Applications.CoverSizes
import ConductorDescent.Applications.CoverProducts
public import ConductorDescent.Applications.BandSpans

/-!
# A necessary size condition at the four endpoints

If both extreme levels of one row are single pentagons, then
both extreme levels of the other row use at least two pentagons.
A marked pentagon contributes four physical sites.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

variable {U V : Heights} {a b : ℤ} {w : ℕ}

/-- The implication for one ordering of the two rows. -/
@[expose]
def Ends (U V : Heights) (a b : ℤ) (w : ℕ) : Prop :=
  (sites U a).card ≤ 5 → (sites U (a + w)).card ≤ 5 →
    9 ≤ (sites V b).card ∧ 9 ≤ (sites V (b + w)).card

private theorem recorded (U : Heights) (a : ℤ) (w : ℕ) (d : ZMod 29) :
    outer U a w (Multiplicative.ofAdd (-d)) =
      (differenceCount (sites U (a + w)) (sites U a) d : ZMod 5) := by
  rw [outer, cross, ← Multiplicative.ofAdd.sum_comp, ThinProducts.column_count]
  simp only [sites, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, level,
    ← ofAdd_add, sub_eq_add_neg, ite_mul, one_mul, zero_mul, ite_and]

theorem endpoints (h : Band U a w) (g : Band V b w) (hc : Counts 0 U V)
    (hi : ∃ i, a < U i ∧ U i < a + w) (hj : ∃ i, b < V i ∧ V i < b + w) :
    Ends U V a b w ∧ Ends V U b a w := by
  obtain ⟨ha, hb⟩ := h.lengths hc.first hi
  obtain ⟨hx, hy⟩ := g.lengths hc.second hj
  have hv (d) : 5 ∣ differenceCount (sites U (a + w)) (sites U a) d +
      differenceCount (sites V (b + w)) (sites V b) d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, ← recorded, ← recorded]
    exact extreme h g hc _
  exact ⟨fun hl hh => (ThinProducts.small hb ha hy hx hv hh hl).symm,
    fun hl hh => (ThinProducts.small hy hx hb ha (fun d => by rw [add_comm]; exact hv d)
      hh hl).symm⟩

end ConductorDescent.HeightFactors
