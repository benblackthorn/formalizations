module

public import ConductorDescent.Boundary.Roots
import ConductorDescent.Boundary.Energy
import ConductorDescent.Boundary.Splitting

/-!
# Both row sums can be phased to −1

A sum of one would require an actual entry one. Removing it leaves a
vanishing multiset of even length below `2p`. A sum of zero would make
the row a single cycle of prime length `n = 2p − 1`. The `n` products of
that row and the two corrections then give too many `n`th roots in a
corrected lag list. With both exclusions in hand, apply the energy identity.
-/

public section

namespace ConductorDescent.Boundary

universe u

/-! ## The positive sign is impossible -/

variable {I : Type u} [Fintype I]

private theorem cycle_remainder {k p : ℕ} (ko : Odd k) (least : p = k.minFac)
    (X Y : Multiset ℂ)
    (pos : AllLetters k Y) (inc : X ≤ Y) (eq : X.sum = Y.sum) (small : Y.card ≤ 4 * p) :
    ∃ R : Multiset ℂ, Y = X + R ∧ Cycles k R := by
  obtain ⟨R, e⟩ := exists_add_of_le inc
  refine ⟨R, e, short_zero_cycles ko least R ?_ ?_ ?_⟩
  · exact fun z hz => pos z (e ▸ (Multiset.mem_add.mpr (Or.inr hz)))
  · have h := congrArg Multiset.card e
    rw [Multiset.card_add] at h
    omega
  · rw [e, Multiset.sum_add] at eq
    exact add_eq_left.mp eq.symm

private theorem rowSum_ne_one {k p : ℕ} (least : p = k.minFac) (pp : p.Prime)
    (ko : Odd k) (n : Fintype.card I = 2 * p - 1)
    (A : I → ℂ) (hA : IsRow k A) : rowSum A ≠ 1 := by
  classical
  intro sign
  let Y := rowBag A
  let X : Multiset ℂ := {1}
  have sizeY : Y.card = 2 * p - 1 := (card_rowBag A).trans n
  have sizeX : X.card = 1 := rfl
  have eq : X.sum = Y.sum := by
    change ({1} : Multiset ℂ).sum = rowSum A
    simpa using sign.symm
  have posX : AllLetters k X := by
    intro z hz
    rw [show z = 1 from Multiset.mem_singleton.mp hz]
    exact one_pow _
  have posY : AllLetters k Y := letters_rowBag A hA
  have podd := Odd.of_dvd_nat ko (least ▸ Nat.minFac_dvd k : p ∣ k)
  have p3 := odd_ge_three pp podd
  have inc := contain_if_small ko.pos least pp X Y posX posY (by omega) eq (by
    intro q next
    have pq := next.lt
    have gap : p + 2 ≤ q := by
      obtain ⟨a, ha⟩ := Odd.of_dvd_nat ko next.dvd
      obtain ⟨b, hb⟩ := podd
      omega
    rw [sizeX, sizeY]
    have high : 2 * (p + 1) ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega)
  obtain ⟨R, er, cyc⟩ := cycle_remainder ko least X Y posY inc eq (by omega)
  have cardR := congrArg Multiset.card er
  rw [Multiset.card_add, sizeX, sizeY] at cardR
  obtain ⟨b, hb⟩ := cyc.odd_of_short ko (by omega) (by omega)
  omega

private theorem negative_phase {k p : ℕ} (ko : Odd k) (least : p = k.minFac)
    (pp : p.Prime) (n : Fintype.card I = 2 * p - 1)
    (A : I → ℂ) (hA : IsRow k A) (nz : rowSum A ≠ 0) (dh : (rowSum A) ^ (2 * k) = 1) :
    ∃! a : ℂ, IsLetter k a ∧ rowSum (phase a A) = -1 := by
  have notpos : ¬ IsLetter k (rowSum A) := by
    intro pos
    have inv : IsLetter k (rowSum A)⁻¹ := (invPhase ⟨rowSum A, pos⟩).2
    apply rowSum_ne_one least pp ko n _ (phase_row _ inv A hA)
    rw [rowSum_phase, inv_mul_cancel₀ nz]
  have he : (rowSum A ^ k) ^ 2 = 1 := by simpa only [pow_mul'] using dh
  have neg : rowSum A ^ k = -1 := (sq_eq_one_iff.mp he).resolve_left notpos
  have hs : rowSum (phase (-(rowSum A)⁻¹) A) = -1 := by simp [rowSum_phase, nz]
  refine ⟨-(rowSum A)⁻¹, ⟨?_, hs⟩, fun a ha => phase_unique A ha.2 hs⟩
  change (-(rowSum A)⁻¹) ^ k = 1
  rw [ko.neg_pow, inv_pow, neg]
  norm_num

/-! ## Excluding a zero sum -/

/-- The number of entries in the subgroup of `n`th roots, including repetitions. -/
private noncomputable def hits (n : ℕ) (X : Multiset ℂ) : ℕ :=
  (X.map (· ^ n)).count 1

private theorem hits_add (n : ℕ) (X Y : Multiset ℂ) :
    hits n (X + Y) = hits n X + hits n Y := by
  simp [hits]

private theorem hits_cycle {k n q : ℕ} (hk : k ≠ 0) (hn : n.Prime) (hq : q.Prime)
    (diff : q ≠ n) {θ : ℂ} (hθ : IsLetter k θ) : hits n (cycleBag q θ) ≤ 1 := by
  apply Multiset.nodup_iff_count_le_one.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  rw [Multiset.card_map, card_cycleBag]
  exact distinct_powers hk hn hq diff θ hθ

/-- A corrected list of length `4p` cannot have `2p+1` entries in `μ_(2p−1)`.
Four `p`-cycles give at most four. A cycle of length greater than `2p` gives
at most one and leaves at most `2p-1` other entries. -/
private theorem hits_bound {k p : ℕ} (ko : Odd k)
    (least : p = k.minFac) (pp : p.Prime) (hn : (2 * p - 1).Prime)
    {X : Multiset ℂ} (h : Cycles k X) (mass : X.card = 4 * p) :
    hits (2 * p - 1) X ≤ 2 * p := by
  have low := pp.two_le
  rcases h.four_or_long ko pp least mass with four | ⟨q, θ, qp, ph, big, inc⟩
  · obtain ⟨_, _, ⟨a, b, ha, hb, rfl⟩, ⟨c, d, hc, hd, rfl⟩, rfl⟩ := four
    have one {z : ℂ} (hz : IsLetter k z) := hits_cycle ko.pos.ne' hn pp (by omega) hz
    simp only [hits_add]
    exact (add_le_add (add_le_add (one ha) (one hb))
      (add_le_add (one hc) (one hd))).trans (by omega)
  obtain ⟨Y, rfl⟩ := exists_add_of_le inc
  rw [Multiset.card_add, card_cycleBag] at mass
  have few := hits_cycle ko.pos.ne' hn qp (by omega) ph
  have tail : hits (2 * p - 1) Y ≤ Y.card := by
    simpa [hits] using Multiset.count_le_card (1 : ℂ) (Y.map (· ^ (2 * p - 1)))
  rw [hits_add]
  omega

variable {G : Type u} [Group G] [Fintype G]

private theorem rowSum_ne_zero {k p : ℕ} (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (n : Fintype.card G = 2 * p - 1) (A B : G → ℂ)
    (hA : IsRow k A) (hB : IsRow k B)
    (pair : LagEquations A B) : rowSum A ≠ 0 := by
  intro zero
  have hp := odd_ge_three pp (Odd.of_dvd_nat ko (show p ∣ k from least ▸ Nat.minFac_dvd k))
  have size : (rowBag A).card = 2 * p - 1 := (card_rowBag A).trans n
  have cyc := short_zero_cycles ko least _ (letters_rowBag A hA) (by omega) zero
  obtain ⟨q, θ, prime, _, ph, bag⟩ := cyc.one_if_short (by omega) (by omega)
  have eq : q = 2 * p - 1 := by simpa [bag] using size
  subst q
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne (1 : G)
  obtain ⟨mass, parts⟩ := corrected_lag ko least pp n hA hB pair ht
  have small := hits_bound ko least pp prime parts mass
  have fixed (i : G) : A i ^ (2 * p - 1) = θ ^ (2 * p - 1) := by
    apply cycle_power prime
    rw [← bag]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  have full : hits (2 * p - 1) (products t A) = Fintype.card G := by
    unfold products
    rw [hits, Multiset.count_map, Multiset.filter_eq_self.mpr, card_rowBag]
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    rw [star_eq_inv ko.pos.ne' (hA _), mul_pow, inv_pow, fixed, fixed,
      mul_inv_cancel₀ (pow_ne_zero _ (letter_ne_zero ko.pos.ne' ph))]
  have two : hits (2 * p - 1) {1, 1} = 2 := by simp [hits]
  rw [hits_add, hits_add, full, two] at small
  omega

/-- Each of the two sums has a unique normalizing multiplier in the original alphabet. -/
theorem normalizing_phases {k p : ℕ} (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : Fintype.card G = 2 * p - 1) (A B : G → ℂ)
    (hA : IsRow k A) (hB : IsRow k B) (pair : LagEquations A B) :
    (∃! a : ℂ, IsLetter k a ∧ rowSum (phase a A) = -1) ∧
    (∃! b : ℂ, IsLetter k b ∧ rowSum (phase b B) = -1) := by
  have pp : p.Prime := least ▸ Nat.minFac_prime (by omega)
  have nzA := rowSum_ne_zero ko least pp n A B hA hB pair
  have nzB := rowSum_ne_zero ko least pp n B A hB hA (swap_lags pair)
  obtain ⟨d, e⟩ := rowSum_pow ko.pos ko A B hA hB pair nzA nzB
  exact ⟨negative_phase ko least pp n A hA nzA d,
    negative_phase ko least pp n B hB nzB e⟩

end ConductorDescent.Boundary
