module

public import ConductorDescent.Interval.GramIncidences

/-!
# The two endpoint degrees

Connectedness propagates the unordered pair of degrees from any
one generator. Their gcd divides every coordinate total, so is
one. Each degree then divides the number of generators by a
separate count of incidences.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u} [Fintype I] [Nonempty I]

namespace Data

variable {A : Data I} {u : V I} {S : Finset (V I)} {c : I → V I → ℤ}

theorem pair_at (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) (i : I) :
    ∃ q r, q ≠ r ∧ active (A.axes S) c i = {q, r} ∧ uses c q + uses c r = A.R := by
  obtain ⟨q, r, ne, eq⟩ := card_eq_two.mp (s.two_axes rep i)
  exact ⟨q, r, ne, eq, by simpa [eq, ne] using s.row_count rep i⟩

omit [Nonempty I] in
private theorem usage_pos {i : I} {q : Axis I} (h : q ∈ active (A.axes S) c i) :
    0 < uses c q := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩

theorem degree_pair (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = A.R ∧
      ∀ i, ∀ q ∈ active (A.axes S) c i, uses c q = a ∨ uses c q = b := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨q, r, _, eq, sum⟩ := pair_at s rep i
  let holds := fun j => ∀ t ∈ active (A.axes S) c j, uses c t = uses c q ∨ uses c t = uses c r
  have seed : holds i := by
    intro t ht
    rw [eq, mem_insert, mem_singleton] at ht
    exact ht.imp (congrArg _) (congrArg _)
  have step (j k : I) (hj : holds j) (adj : A.B (atom j) (atom k) ≠ 0) : holds k := by
    obtain ⟨t, tj, tk⟩ := s.share rep adj
    have known := hj t tj
    obtain ⟨x, y, _, pair, both⟩ := pair_at s rep k
    intro z hz
    rw [pair, mem_insert, mem_singleton] at tk hz
    rcases tk with rfl | rfl <;> rcases hz with rfl | rfl <;> omega
  exact ⟨uses c q, uses c r, usage_pos (i := i) (A := A) (S := S) (by simp [eq]),
    usage_pos (i := i) (A := A) (S := S) (by simp [eq]), sum, A.conn holds ⟨i, seed⟩ step⟩

theorem coprime_degrees (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) {a b : ℕ}
    (degrees : ∀ i, ∀ q ∈ active (A.axes S) c i, uses c q = a ∨ uses c q = b) :
    a.Coprime b := by
  apply s.usage_div rep
  intro q hq
  by_cases hit : ∃ i, coordinate (c i) q ≠ 0
  · obtain ⟨i, hi⟩ := hit
    rcases degrees i q (mem_filter.mpr ⟨hq, hi⟩) with e | e
    · rw [e]; exact Nat.gcd_dvd_left _ _
    · rw [e]; exact Nat.gcd_dvd_right _ _
  push Not at hit
  simp [uses, hit]

theorem degree_divides (s : A.Simple u S)
    (rep : ∀ i, A.B (combine S (c i)) = A.B (atom i)) {a b : ℕ}
    (sum : a + b = A.R) (ne : a ≠ b)
    (degrees : ∀ i, ∀ q ∈ active (A.axes S) c i, uses c q = a ∨ uses c q = b) :
    a ∣ Fintype.card I := by
  let L := (A.axes S).filter fun q => uses c q = a
  have one (i : I) : (L.filter (fun q => coordinate (c i) q ≠ 0)).card = 1 := by
    have eq : L.filter (fun q => coordinate (c i) q ≠ 0) =
        (active (A.axes S) c i).filter (fun q => uses c q = a) := by
      ext q
      simp [L, active, and_left_comm, and_comm]
    obtain ⟨q, r, qr, pr, sizes⟩ := pair_at s rep i
    have left := degrees i q (by simp [pr])
    have right := degrees i r (by simp [pr])
    rw [eq, pr, card_filter, sum_insert (by simp [qr]), sum_singleton]
    split_ifs <;> omega
  have total : (∑ q ∈ L, uses c q) = Fintype.card I := by
    calc
      _ = ∑ i, (L.filter (fun q => coordinate (c i) q ≠ 0)).card := by
        simp only [uses, card_filter]
        exact sum_comm
      _ = _ := by simp [one]
  rw [← total]
  exact dvd_sum fun q hq => (mem_filter.mp hq).2.symm ▸ dvd_refl _

/-- The factor restriction for one connected integral Gram matrix. -/
theorem factors (A : Data I) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b = A.R ∧ a.Coprime b ∧ a * b ∣ Fintype.card I := by
  obtain ⟨_, _, s⟩ := A.simple_roots
  obtain ⟨_, rep⟩ := A.coefficients s.1.2
  obtain ⟨a, b, pa, pb, sum, degrees⟩ := degree_pair s rep
  have cop := coprime_degrees s rep degrees
  have ne : a ≠ b := by
    intro h
    subst b
    have one : a = 1 := by simpa [Nat.Coprime] using cop
    have high := A.high
    omega
  have left := degree_divides s rep sum ne degrees
  have right := degree_divides s rep ((Nat.add_comm _ _).trans sum) ne.symm
    (fun i q h => (degrees i q h).symm)
  rcases le_total a b with h | h
  · exact ⟨a, b, pa, h, sum, cop, cop.mul_dvd_of_dvd_of_dvd left right⟩
  exact ⟨b, a, pb, h, (Nat.add_comm _ _).trans sum, cop.symm,
    cop.symm.mul_dvd_of_dvd_of_dvd right left⟩

end Data

end ConductorDescent.Interval.Gram
