module

public import Cyc22SquareTraces
public import Cyc22SquareSlack
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- The only rank input for passing to the non-forced region.
The first branch has more column doubles than minority rows.
The second has more columns in one parity than distinct row residues. -/
@[expose] def EdgeFull (q : C22ProjectiveRoot) : Prop :=
  ∀ p : Masks, p.1.card ≤ p.2.card → Fits p → ¬ Slack p →
    (c22OrderedFourierMinor q p.1 p.2).rank = p.1.card

/-- Incidence loss restricted to admissible masks. -/
@[expose] def trimmed (q : C22ProjectiveRoot) (p : Masks) : ℤ :=
  if Fits p then loss q (sites p) else 0

/-- Admissible ordered pairs of masks of the same size. -/
def squareMasks (s : ℕ) : Finset Masks := (shape s s).filter Fits

theorem mem_squareMasks {s : ℕ} {T : Masks} :
    T ∈ squareMasks s ↔ T ∈ shape s s ∧ Fits T := Finset.mem_filter

/-- Square loss or weighted trace sum according to whether the two widths agree. -/
@[expose] def localMoment (q : C22ProjectiveRoot) (m n s : ℕ) (T : Masks) : ℤ :=
  if m = n then loss q (sites T) else
    ∑ B ∈ traces q (sites T) (ports s T), (ways m n s B : ℤ)

/-- A rejected square and any positive non-forced proper child
would contradict the edge full-rank test. -/
theorem rejected_zero {q : C22ProjectiveRoot} {m n s : ℕ} {T : Masks}
    (hedge : EdgeFull q) (hmn : m ≤ n) (hT : T ∈ shape s s) (hf : ¬ Fits T) :
    (∑ p ∈ children m n T, trimmed q p) = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases h : Fits p
  · have hc := mem_shape.mp (mem_children.mp hp).1
    have ht := mem_shape.mp hT
    have hns : ¬ Slack p := fun hs =>
      hf (fits_of_slack (mem_children.mp hp).2 (ht.1.trans ht.2.symm) hs)
    have hle : p.1.card ≤ p.2.card := by rw [hc.1,hc.2]; exact hmn
    rw [trimmed, ite_eq_left h, loss_sites, hedge p hle h hns, sub_self]
  · rw [trimmed, ite_eq_right h]

theorem accepted_sum {q : C22ProjectiveRoot} {m n s : ℕ} {T : Masks}
    (hT : T ∈ shape s s) (hf : Fits T)
    (hm : m ≤ s) (hn : s ≤ n) (hb : n = s ∨ s = 11)
    (hc : m < n → Caps q (sites T) (ports s T)) :
    (∑ p ∈ children m n T, trimmed q p) = localMoment q m n s T := by
  calc
    _ = ∑ p ∈ children m n T, loss q (sites p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [trimmed,ite_eq_left (fits_below (mem_children.mp hp).2 hf)]
    _ = profile q m n s T := profile_eq hT hm hn hb hc
    _ = _ := by
      by_cases h : m = n
      · simp only [profile,localMoment,h,ite_true]
      · rw [localMoment,ite_eq_right h,profile_eq_traces hb h]

/-- A binomial incidence identity on the literal non-forced masks,
with no division, evaluated table, arbitrary support list or relabelling. -/
theorem square_incidence {q : C22ProjectiveRoot} {m n s : ℕ}
    (hedge : EdgeFull q) (hm : m ≤ s) (hn : s ≤ n) (hb : n = s ∨ s = 11)
    (hc : ∀ T ∈ squareMasks s, m < n → Caps q (sites T) (ports s T)) :
    (∑ T ∈ squareMasks s, localMoment q m n s T) =
      (multiplicity m n s : ℤ) * ∑ p ∈ shape m n, trimmed q p := by
  rw [← count hm hn (trimmed q), squareMasks, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  by_cases hf : Fits T
  · rw [ite_eq_left hf]
    exact (accepted_sum hT hf hm hn hb (hc T (Finset.mem_filter.mpr ⟨hT,hf⟩))).symm
  · rw [ite_eq_right hf]
    exact (rejected_zero hedge (hm.trans hn) hT hf).symm

theorem native_sign {q : C22ProjectiveRoot} {m n : ℕ} (hmn : m ≤ n) :
    (∑ p ∈ shape m n, if Fits p then c22LiteralResidualSignedDeficit q p else 0) =
      (-1 : ℤ)^(m+n) * ∑ p ∈ shape m n, trimmed q p := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_shape.mp hp
  have hle : p.1.card ≤ p.2.card := by rw [h₁,h₂]; exact hmn
  by_cases h : Fits p
  · rw [ite_eq_left h,trimmed,ite_eq_left h,deficit_sites q hle,h₁,h₂]
  · rw [ite_eq_right h,trimmed,ite_eq_right h,mul_zero]

/-- A scalar check on a computed square moment translates to the
original signed contribution. The multiplier must be positive. -/
theorem checked_shape {q : C22ProjectiveRoot} {m n s : ℕ} {z : ℤ}
    (hedge : EdgeFull q) (hm : m ≤ s) (hn : s ≤ n) (hs : s ≤ 22)
    (hb : n = s ∨ s = 11)
    (hc : ∀ T ∈ squareMasks s, m < n → Caps q (sites T) (ports s T))
    (hz : (∑ T ∈ squareMasks s, localMoment q m n s T) =
      (multiplicity m n s : ℤ) * z) :
    (∑ p ∈ shape m n, if Fits p then c22LiteralResidualSignedDeficit q p else 0) =
      (-1 : ℤ)^(m+n) * z := by
  have hmpos := multiplicity_pos hm hn hs
  have hne : (multiplicity m n s : ℤ) ≠ 0 := by omega
  have he := (square_incidence hedge hm hn hb hc).symm.trans hz
  have hu := mul_left_cancel₀ hne he
  rw [native_sign (hm.trans hn), hu]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
