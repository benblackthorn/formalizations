module

public import ConductorDescent.Applications.TwinChoices

/-!
# Reading the autocorrelation terms

The three disjoint masks give the word of weights directly.
The last autocorrelation depends on the chosen signs.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Motion DigitCheck

open Triples

/-- Autocorrelation of a word on additive time. -/
@[expose]
def norm (x : Coeffs) (t : ZMod 29) : ZMod 5 := ∑ i, x i * x (i + t)

/-- Trace pairing, with the unknown signs in the first argument. -/
@[expose]
def trace (u v : Coeffs) (t : ZMod 29) : ZMod 5 := ∑ i, (v (i + t) + v (i - t)) * u i

/-- The equations passed to the linear test. -/
@[expose]
def Law (L S D : Part) (u v : Coeffs) : Prop :=
  ∀ t, trace u v t + ((norm (ink L + weight S D) t + norm (ink L) t + 2) + norm v t) = 0

variable {l s d : ℕ → ℕ} {p w m o i : ℕ} {x : Coeffs} {f : ℕ → Lanes}

theorem of_energy (h : ∀ i < 29, (f i).atBit p = x i) (t : ℕ) :
    (energy f t).atBit p = norm x t := by
  rw [energy, at_total, OddCatalog.sum_sites, norm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [at_times, h _ j.val_lt, h _ (Nat.mod_lt _ (by decide))]
  simp only [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_add]

theorem marked (l : ℕ → ℕ) (p : ℕ) (hi : i < 29) :
    (mark (l i)).atBit p = ink (read l p) i := by
  simp only [at_mark, ink, mem_read, ZMod.val_natCast_of_lt hi]

private theorem joined (h : Placed (read l p) (read s p) (read d p)) (hi : i < 29) :
    (⟨l i ||| s i ||| d i, d i, 0⟩ : Lanes).atBit p =
      (ink (read l p) + weight (read s p) (read d p)) i := by
  have ha : (i : ZMod 29) ∈ read l p → (i : ZMod 29) ∉ read s p :=
    fun hx => Finset.disjoint_left.mp h.first hx
  have hb : (i : ZMod 29) ∈ read l p → (i : ZMod 29) ∉ read d p :=
    fun hx => Finset.disjoint_left.mp h.second hx
  have hc : (i : ZMod 29) ∈ read s p → (i : ZMod 29) ∉ read d p :=
    fun hx => Finset.disjoint_left.mp h.separate hx
  simp only [Lanes.atBit, Nat.testBit_or, Nat.zero_testBit, Pi.add_apply, weight,
    ink, mem_read, ZMod.val_natCast_of_lt hi] at *
  cases hl : (l i).testBit p <;> cases hs : (s i).testBit p <;> cases hd : (d i).testBit p <;>
    first | decide | exact (ha hl hs).elim | exact (hb hl hd).elim | exact (hc hs hd).elim

theorem fixed_term (h : Placed (read l p) (read s p) (read d p)) (hp : p < w) (ho : o < m)
    (t : ℕ) :
    let a := fun i => (⟨l i ||| s i ||| d i, d i, 0⟩ : Lanes)
    let b := plus (plus (energy a t) (energy (fun i => mark (l i)) t))
      ⟨DigitCheck.mask w, DigitCheck.mask w, 0⟩
    (broadcast w m b).atBit (o * w + p) =
      norm (ink (read l p) + weight (read s p) (read d p)) t + norm (ink (read l p)) t + 2 := by
  dsimp only
  rw [← coeff, coeff_broadcast hp ho, at_plus, at_plus,
    of_energy (fun _ hi => joined h hi), of_energy (fun _ hi => marked l p hi)]
  rw [Lanes.atBit, mask_bit hp, Nat.zero_testBit]
  rfl

end ConductorDescent.Twin
