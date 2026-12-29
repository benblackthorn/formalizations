module

public import Cyc22SquareEdge
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Numbers of deletable Fourier and coordinate tags on a loss-one square.
The second mask consists of the *unselected* coordinate sites. -/
@[expose] def lineBin (q : C22ProjectiveRoot) (T : Masks) : ℕ × ℕ :=
  let B := c22LabelResidualMaskEquiv (core q (sites T))
  (11 - B.1.card, B.2.card - 11)

/-- Each actual fitting central square of loss one occurs once, including
the squares on which no deletions are possible. -/
@[expose] def lineSum (q : C22ProjectiveRoot) (f : ℕ × ℕ → ℤ) : ℤ :=
  ∑ T ∈ squareMasks 11, if loss q (sites T) = 1 then f (lineBin q T) else 0

/-- Product of the two prescribed binomial coefficients of a size pair. -/
@[expose] def lineTest (i k : ℕ) (b : ℕ × ℕ) : ℤ :=
  ((b.1.choose i * b.2.choose k : ℕ) : ℤ)

/-- Loss at most one on admissible square masks of width eleven. -/
@[expose] def CentralCap (q : C22ProjectiveRoot) : Prop :=
  ∀ T ∈ squareMasks 11, loss q (sites T) ≤ 1

private theorem line_contact {q : C22ProjectiveRoot} {A E : Labels}
    (h : loss q E = 1) (ha : A ⊆ E) :
    loss q A = if core q E ⊆ A then 1 else 0 := by
  have hu := loss_mono q ha
  by_cases hc : core q E ⊆ A
  · have hl := loss_mono q hc
    rw [core_one h] at hl
    rw [ite_eq_left hc]
    omega
  · have hl := loss_nonneg q A
    have hn : ¬ 0 < loss q A := fun hp => hc (core_le_positive ha hp)
    rw [ite_eq_right hc]
    omega

/-- The same identity on and off the diagonal. The left side is the
rank-derived local moment, not a supplied deletion-count array. -/
theorem central_local {q : C22ProjectiveRoot} {m n : ℕ} {T : Masks}
    (h : CentralCap q) (hm : m ≤ 11) (hn : 11 ≤ n) (hT : T ∈ squareMasks 11) :
    localMoment q m n 11 T =
      if loss q (sites T) = 1 then lineTest (11-m) (n-11) (lineBin q T) else 0 := by
  obtain ⟨ht,hf⟩ := mem_squareMasks.mp hT
  have hc := h _ hT
  rw [← accepted_sum (T := T) (s := 11) (q := q) ht hf hm hn (.inr rfl)
    (fun _ => caps_of_one _ hc)]
  by_cases hl : loss q (sites T) = 1
  · rw [ite_eq_left hl]
    let B := c22LabelResidualMaskEquiv (core q (sites T))
    have he : sites B = core q (sites T) := sites_mask _
    have hb : Below B T := by
      apply sites_subset.mp
      rw [he]
      exact core_subset q _
    calc
      _ = ∑ p ∈ children m n T, if Below B p then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ht' := (mem_children.mp hp).2
        rw [trimmed, ite_eq_left (fits_below ht' hf), line_contact hl (sites_subset.mpr ht'),
          ← he]
        simp only [sites_subset]
      _ = (ways m n 11 B : ℤ) := by rw [Finset.sum_boole, interval_card hm hn ht hb]
      _ = _ := rfl
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun p hp => ?_
    have ht' := (mem_children.mp hp).2
    rw [trimmed, ite_eq_left (fits_below ht' hf)]
    have hu := loss_mono q (sites_subset.mpr ht')
    have hz := loss_nonneg q (sites p)
    omega

theorem central_sum {q : C22ProjectiveRoot} {m n : ℕ}
    (h : CentralCap q) (hm : m ≤ 11) (hn : 11 ≤ n) :
    (∑ T ∈ squareMasks 11, localMoment q m n 11 T) =
      lineSum q (lineTest (11-m) (n-11)) := by
  unfold lineSum
  exact Finset.sum_congr rfl fun _ hT => central_local h hm hn hT

/-- Each positive child has all its labelled extensions. No rank
calculation, multiset quotient, or parity symmetry is assumed here. -/
theorem central_dvd {q : C22ProjectiveRoot} {m n : ℕ}
    (h : CentralCap q) (hm : m ≤ 11) (hn : 11 ≤ n) :
    (multiplicity m n 11 : ℤ) ∣ lineSum q (lineTest (11-m) (n-11)) := by
  refine ⟨∑ p ∈ shape m n, trimmed q p, ?_⟩
  rw [← central_sum h hm hn]
  exact square_incidence (edge_full q) hm hn (.inr rfl)
    (fun T hT _ => caps_of_one _ (h T hT))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
