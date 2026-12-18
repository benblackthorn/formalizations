module

public import ConductorDescent.Applications.TwinRead
import ConductorDescent.Applications.TwinTrits

/-!
# Every placement survives the trit screen

No number of assignments is inferred from the matrix rank
alone. A physical word gives an explicit position passing
the weight and sign tests, with a unique decoded triple.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open Triples

/-- Decode the ten-set and its simple and double sites.
The low coordinate recovers the seed. -/
@[expose]
def result (a w d p : ℕ) : Triple :=
  (seed (a + p % w), read (simple (values a w d)) p, read (twice (values a w d)) p)

variable {L S D : Part} {a w p d : ℕ}

private theorem kept_site (hp : p < w * 3 ^ d) (hq : w * 3 ^ d ≤ OddCatalog.width)
    (h : Placed L S D) (he : Reads (values a w d) p S D) :
    (eligible a w d).testBit p = true := by
  let x := values a w d
  have hn : (Plane.anyBit (fun i => (x i).nz &&& (x i).neg) 29).testBit p = false := by
    apply Bool.eq_false_iff.mpr
    rintro hx
    obtain ⟨j, hj, hh⟩ := Plane.anyBit_iff.mp hx
    exact Bool.false_ne_true ((he.bits h.separate hj).2.2.2.symm.trans hh)
  rw [eligible, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    mask_bit hp, hn, Bool.true_xor, Bool.not_false, Bool.true_and, Bool.true_and]
  have hc := h.mass
  refine Plane.anyBit_iff.mpr ⟨D.card, by omega, ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true, bit_size (hp.trans_le hq) (by omega),
    bit_size (hp.trans_le hq) (by omega)]
  obtain ⟨h₁, h₂, _⟩ := he.unpack h.separate
  rw [h₁, h₂, Finset.card_union_of_disjoint h.separate]
  omega

theorem Placed.kept (h : Placed (seed (a + p)) S D) (hp : p < w)
    (hv : valid a w d = true) :
    ∃ j < OddCatalog.width, (eligible a w d).testBit j = true ∧
      result a w d j = (seed (a + p), S, D) := by
  obtain ⟨o, ho, hx⟩ := reconstruct (h.solve hp) hp hv (fun i _ => h.trits i)
  have he : Reads (values a w d) (o * w + p) S D := hx
  have hq : w * 3 ^ d ≤ OddCatalog.width := by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1
  have hj := field_bound hp ho
  refine ⟨_, hj.trans_le hq, kept_site hj hq h he, ?_⟩
  obtain ⟨_, hd, hs⟩ := he.unpack h.separate
  rw [result, hs, hd, Nat.mul_comm o w, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

end ConductorDescent.Twin
