module

public import ConductorDescent.SmallNorm.ProjectedLevels
public import ConductorDescent.SmallNorm.SignedPeriod
public import ConductorDescent.Interval.Threshold
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.Interval.TriangleLists
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.ListCycles

/-!
# Long cycles at length twenty-two

If the primes between five and seventeen are absent, the
three-prime bound splits every corrected lag. A cycle of length
at least seventeen leaves room for at most one more cycle. Both
must contain one. Projecting at the long prime would therefore
give a strictly positive contribution to the summed energy and
no negative contributions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k q : ℕ} {X : Multiset ℂ}

/-- No intermediate prime is available to occur in a corrected list. -/
@[expose]
def Gap (k : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ k → r = 3 ∨ r = 5 ∨ 17 ≤ r

theorem Gap.threshold (gap : Gap k) : BelowThreshold k 22 := by
  intro a b c ap bp cp ad bd cd ab bc
  have := gap a ap ad
  have := gap b bp bd
  have := gap c cp cd
  have low : 3 * (b - 1) ≤ a * (b - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem long_shape (hk : 0 < k) (gap : Gap k) (size : X.card = 22)
    (two : 2 ≤ X.count 1) (split : Cycles k X) :
    LengthCycles k (fun r => r = 3 ∨ r = 5) X ∨
    ∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ ∀ p : ℕ, p.Prime → 17 ≤ p →
      (X.map (· ^ p)).sum = if q = p then (p : ℂ) else 0 := by
  obtain ⟨Y, Z, eq, first, next⟩ := separate_cycles split (fun r => r = 3 ∨ r = 5)
  rw [eq, Multiset.card_add] at size
  have lower (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (out : ¬ (r = 3 ∨ r = 5)) : 17 ≤ r := by
    have := gap r rp rd
    omega
  rcases next.at_most_one lower (by omega) with empty | ⟨q, a, qp, qd, ha, ne, form⟩
  · exact .inl (by rw [eq, empty, add_zero]; exact first)
  have large := lower q qp qd ne
  rw [form] at eq
  rw [form, card_cycleBag] at size
  have small (r : ℕ) (_ : r.Prime) (_ : r ∣ k) (valid : r = 3 ∨ r = 5) : 3 ≤ r := by omega
  rcases first.at_most_one small (by omega) with empty | ⟨r, b, rp, rd, hb, ok, shape⟩
  · rw [eq, empty, zero_add, Triangles.cycle_multiplicity qp (letter_ne_zero hk.ne' ha)] at two
    split at two <;> omega
  rw [eq, shape, Multiset.count_add, Triangles.cycle_multiplicity qp (letter_ne_zero hk.ne' ha),
    Triangles.cycle_multiplicity rp (letter_ne_zero hk.ne' hb), one_pow, one_pow] at two
  have base : a ^ q = 1 := by split_ifs at two <;> first | omega | grind
  refine .inr ⟨q, qp, large, fun p pp big => ?_⟩
  rw [eq, shape, Multiset.map_add, Multiset.sum_add, off_block rp rd hb
    ((Nat.coprime_primes pp rp).mpr (by omega)), zero_add]
  by_cases e : q = p
  · subst p
    rw [ite_eq_left rfl, collapse qp, base, mul_one]
  rw [ite_eq_right e, off_block qp qd ha ((Nat.coprime_primes pp qp).mpr (Ne.symm e))]

private theorem positive_lag (hk : 0 < k) (gap : Gap k) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (t : G) (ne : t ≠ 1) :
    ShortLag k A B t ∨
    ∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ ∀ p : ℕ, p.Prime → 17 ≤ p →
      ((rowBag (correctedList A B t)).map (· ^ p)).sum = if q = p then (p : ℂ) else 0 := by
  have len : (rowBag (correctedList A B t)).card = 22 := by rw [corrected_length, size]
  have two : 2 ≤ powerCount 1 1 (rowBag (correctedList A B t)) := by
    rw [corrected_count]
    omega
  have row : IsRow k (correctedList A B t) := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  exact long_shape hk gap len (by simpa [powerCount] using two)
    (cycles_below_threshold hk (letters_rowBag _ row) (by rw [len]; exact gap.threshold)
      (corrected_zero pair ne))

theorem short_lags (hk : 0 < k) (gap : Gap k) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (left : ShortRow k (rowBag A))
    (right : ShortRow k (rowBag B)) (t : G) (ne : t ≠ 1) : ShortLag k A B t := by
  classical
  rcases positive_lag hk gap size pair t ne with good | ⟨q, qp, big, project⟩
  · exact good
  let f (x : G) := (((rowBag (correctedList A B x)).map (· ^ q)).sum).re
  have pos : 0 < ∑ x ∈ univ.erase 1, f x := by
    apply sum_pos'
    · intro x hx
      rcases positive_lag hk gap size pair x (mem_erase.mp hx).1 with h | ⟨p, _, _, score⟩
      · have vanish := LengthCycles.powered h (u := q)
          (fun r rp _ ok => (Nat.coprime_primes qp rp).mpr (by omega))
        simp [f, vanish]
      unfold f
      rw [score q qp big]
      split <;> simp
    refine ⟨t, mem_erase.mpr ⟨ne, mem_univ _⟩, ?_⟩
    unfold f
    rw [project q qp big, ite_eq_left rfl, Complex.natCast_re]
    exact_mod_cast qp.pos
  have ct := (Nat.coprime_primes qp (by decide : Nat.Prime 3)).mpr (by omega)
  have cf := (Nat.coprime_primes qp (by decide : Nat.Prime 5)).mpr (by omega)
  have l : ‖rowSum (fun x => A x ^ q)‖ = 1 := (left.power_of_coprime ct cf).unit
  have r : ‖rowSum (fun x => B x ^ q)‖ = 1 := (right.power_of_coprime ct cf).unit
  unfold f at pos
  rw [← Complex.re_sum, projected_identity hk pair.1 pair.2.1, l, r] at pos
  norm_num at pos

end ConductorDescent.SmallNorm.Time.Ten
