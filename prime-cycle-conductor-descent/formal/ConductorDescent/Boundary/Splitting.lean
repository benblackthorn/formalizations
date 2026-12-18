module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Slices

/-!
# Vanishing lists of length at most four times the least prime

Induct on the odd alphabet order `k = r * m`, removing its largest prime divisor `r`.
If `r` occurs once, all slices have equal sum. A shortest slice is contained
in every slice by the shortage bound. Subtract it everywhere to obtain
`r`-cycles and vanishing lists over `μₘ`. If `r` is repeated, the slices
already vanish.

At length `2p` every cycle has length `p`. At length `4p` the same conclusion
holds unless one cycle has length greater than `2p`. We use these two cases
for the completed row and the corrected lag list respectively.
-/

public section

namespace ConductorDescent.Boundary

universe u

open Finset

/-! ## Comparing the lengths of the slices -/

theorem odd_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have htwo := hp.two_le
  rcases ho with ⟨a, ha⟩
  omega

private theorem exists_greatest_prime_factor {k : ℕ} (hk : 1 < k) :
    ∃ r, r.Prime ∧ r ∣ k ∧ ∀ s, s.Prime → s ∣ k → s ≤ r := by
  classical
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have nz : k ≠ 0 := by omega
  have hn : k.primeFactors.Nonempty := ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hd, nz⟩⟩
  let R := k.primeFactors.max' hn
  have hR : R ∈ k.primeFactors := Finset.max'_mem _ hn
  have hs := Nat.mem_primeFactors.mp hR
  exact ⟨R, hs.1, hs.2.1, fun q hq dq => Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq, dq, nz⟩)⟩

private theorem least_prime_preserved {r m : ℕ} (hr : r.Prime) (hm : 1 < m)
    (hmax : ∀ q, q.Prime → q ∣ r * m → q ≤ r) : (r * m).minFac = m.minFac := by
  have hM := Nat.minFac_prime (show m ≠ 1 by omega)
  have hk : 1 < r * m := (Nat.mul_lt_mul_of_pos_left hm hr.pos).trans_le' (by
    simpa using hr.one_lt.le)
  have hp := Nat.minFac_prime (show r * m ≠ 1 by omega)
  have hd : m.minFac ∣ r * m := dvd_trans (Nat.minFac_dvd m) (Nat.dvd_mul_left m r)
  refine le_antisymm (Nat.minFac_le_of_dvd hM.two_le hd) ?_
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (r * m)) with hd1 | hd2
  · rw [(Nat.prime_dvd_prime_iff_eq hp hr).mp hd1]
    exact hmax _ hM hd
  · exact Nat.minFac_le_of_dvd hp.two_le hd2

private theorem finite_mass_lower {r : ℕ} (Y : Fin r → Multiset ℂ) (s : ℕ)
    (hs : ∀ i, s ≤ (Y i).card) : r * s ≤ ∑ i, (Y i).card := by
  have h := sum_le_sum (s := univ) (f := fun _ : Fin r => s) (fun i _ => hs i)
  simpa using h

private theorem finite_mass_erase_lower {r : ℕ} (Y : Fin r → Multiset ℂ) (s : ℕ)
    (hs : ∀ i, s ≤ (Y i).card) (i : Fin r) :
    (r - 1) * s + (Y i).card ≤ ∑ j, (Y j).card := by
  have h := sum_le_sum (s := univ.erase i) (f := fun _ : Fin r => s) (fun j _ => hs j)
  have h' : (r - 1) * s ≤ ∑ j ∈ univ.erase i, (Y j).card := by
    simpa [sum_const, card_erase_of_mem (mem_univ i)] using h
  exact (add_le_add h' (le_refl (Y i).card)).trans_eq
    (sum_erase_add (univ : Finset (Fin r)) (fun j => (Y j).card) (mem_univ i))

/-- If one slice misses a letter from the shortest, the other slices together
force a total length strictly greater than `4p`. -/
private theorem common_slice {r m p : ℕ} (hr : r.Prime)
    (ho : Odd m) (hro : Odd r) (hp : p = m.minFac) (hpr : p.Prime) (hlt : p < r)
    (hmax : ∀ q, q.Prime → q ∣ m → q < r)
    (Y : Fin r → Multiset ℂ) (hY : ∀ i, AllLetters m (Y i))
    (hsum : ∀ i j, (Y i).sum = (Y j).sum)
    (hmass : (∑ i, (Y i).card) ≤ 4 * p) : ∃ u, ∀ i, Y u ≤ Y i := by
  classical
  have hr0 : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr.pos⟩, mem_univ _⟩
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun i : Fin r => (Y i).card) hr0
  let s := (Y u).card
  have hmin (i : Fin r) : s ≤ (Y i).card := hu i (mem_univ i)
  have hpd : p ∣ m := hp ▸ Nat.minFac_dvd m
  have hp3 : 3 ≤ p := odd_ge_three hpr (Odd.of_dvd_nat ho hpd)
  by_cases empty : Y u = 0
  · exact ⟨u, by simp [empty]⟩
  have hs0 : 0 < s := Multiset.card_pos.mpr empty
  have hr5 : 5 ≤ r := by
    rcases hro with ⟨t, ht⟩
    omega
  have hsmall : s < p := by
    by_contra! hn
    have hlow := (Nat.mul_le_mul_left r hn).trans ((finite_mass_lower Y s hmin).trans hmass)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (show 4 < r by omega) hpr.pos)) hlow
  refine ⟨u, ?_⟩
  intro i
  apply contain_if_small ho.pos hp hpr _ _ (hY u) (hY i) hsmall (hsum u i)
  intro q hq
  by_contra! hbad
  change (p - s) * (q - 1) ≤ (Y i).card at hbad
  have hq5 : 5 ≤ q := by
    have qgt := hq.lt
    rcases Odd.of_dvd_nat ho hq.dvd with ⟨t, ht⟩
    omega
  have hqr : q < r := hmax q hq.prime hq.dvd
  have he : q * s + (p - s) * (q - 1) = p * (q - 1) + s := by
    calc
      _ = (q - 1 + 1) * s + (p - s) * (q - 1) := by rw [Nat.sub_add_cancel hq.prime.pos]
      _ = (p - s + s) * (q - 1) + s := by ring
      _ = _ := by rw [Nat.sub_add_cancel hsmall.le]
  have hlo := (add_le_add (Nat.mul_le_mul_right s (show q ≤ r - 1 by omega)) hbad).trans
    ((finite_mass_erase_lower Y s hmin i).trans hmass)
  rw [he] at hlo
  have hbase := Nat.mul_le_mul_left p (show 4 ≤ q - 1 by omega)
  rw [Nat.mul_comm p 4] at hbase
  omega

/-! ## Induction on the alphabet order -/

private theorem bag_one (X : Multiset ℂ) (hX : AllLetters 1 X) :
    X = Multiset.replicate X.card 1 := by
  exact Multiset.eq_replicate_card.mpr (fun z hz => by simpa [IsLetter, roots] using hX z hz)

private theorem trivial_alphabet_same (Y Z : Multiset ℂ)
    (hY : AllLetters 1 Y) (hZ : AllLetters 1 Z) (he : Y.sum = Z.sum) : Y = Z := by
  have hy := bag_one Y hY
  have hz := bag_one Z hZ
  have h : Y.card = Z.card := by
    rw [hy, hz, Multiset.sum_replicate, Multiset.sum_replicate] at he
    simpa using he
  exact hy.trans ((congrArg (fun a => Multiset.replicate a 1) h).trans hz.symm)

private theorem trivial_alphabet_zero (Y : Multiset ℂ) (hY : AllLetters 1 Y)
    (hz : Y.sum = 0) : Cycles 1 Y := by
  rw [trivial_alphabet_same Y 0 hY (by simp [AllLetters]) (by simpa using hz)]
  exact Cycles.nil

private theorem slice_card_bound {r p : ℕ} (Y : Fin r → Multiset ℂ)
    (mass : (∑ i, (Y i).card) ≤ 4 * p) (i : Fin r) : (Y i).card ≤ 4 * p :=
  (single_le_sum (f := fun j => (Y j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans mass

/-- Subtract a slice contained in every slice. Its copies form `r`-cycles, and
each remainder has sum zero and uses only `m`th roots. -/
private theorem subtract_common {r m p : ℕ} (hr : r.Prime) (hm : 0 < m)
    (Y : Fin r → Multiset ℂ) (hY : ∀ i, AllLetters m (Y i)) (hcard : ∀ i, (Y i).card ≤ 4 * p)
    (same : ∀ i j, (Y i).sum = (Y j).sum) (u : Fin r) (hle : ∀ i, Y u ≤ Y i)
    (IH : ∀ Z : Multiset ℂ, AllLetters m Z → Z.card ≤ 4 * p → Z.sum = 0 → Cycles m Z) :
    Cycles (r * m) (∑ i : Fin r, (Y i).map (fun z => (root (r * m) ^ m) ^ i.val * z)) := by
  classical
  let V (i : Fin r) := Y i - Y u
  have he (i : Fin r) : Y u + V i = Y i := add_tsub_cancel_of_le (hle i)
  have hlocal (i : Fin r) : Cycles m (V i) := by
    have hV : V i ≤ Y i := (show V i ≤ Y u + V i from le_add_self).trans_eq (he i)
    apply IH (V i) (fun z hz => hY i z (Multiset.mem_of_le hV hz))
      ((Multiset.card_le_card hV).trans (hcard i))
    have H := congrArg Multiset.sum (he i)
    rw [Multiset.sum_add, same i u] at H
    exact add_left_cancel (H.trans (add_zero (Y u).sum).symm)
  have hpiece : Cycles (r * m) (∑ i : Fin r, (Y u).map (fun z => (root (r * m) ^ m) ^ i.val * z)) :=
    parallel_prime_cycles hr hm _ (fun z hz => letter_of_dvd (Nat.dvd_mul_left m r) (hY u z hz))
  have hrem : Cycles (r * m) (∑ i : Fin r, (V i).map (fun z => (root (r * m) ^ m) ^ i.val * z)) :=
    lift_cycles hr.pos hm V hlocal
  have hrw : (∑ i : Fin r, (Y i).map (fun z => (root (r * m) ^ m) ^ i.val * z)) =
      (∑ i : Fin r, (Y u).map (fun z => (root (r * m) ^ m) ^ i.val * z)) +
      (∑ i : Fin r, (V i).map (fun z => (root (r * m) ^ m) ^ i.val * z)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Multiset.map_add, he i]
  rw [hrw]
  exact hpiece.add hrem

/-- Vanishing lists through length `4p` split into prime cycles, even when `k`
has repeated prime factors. -/
theorem short_zero_cycles {k p : ℕ} (ko : Odd k) (least : p = k.minFac)
    (X : Multiset ℂ) (hX : AllLetters k X) (size : X.card ≤ 4 * p) (hz : X.sum = 0) :
    Cycles k X := by
  classical
  induction k using Nat.strong_induction_on generalizing p X with
  | ind k ih =>
    by_cases one : k = 1
    · subst k
      exact trivial_alphabet_zero X hX hz
    have hk : 1 < k := by have := ko.pos; omega
    obtain ⟨r, hr, ⟨m, rfl⟩, hmax⟩ := exists_greatest_prime_factor hk
    have hm := Odd.of_dvd_nat ko (Nat.dvd_mul_left m r)
    have lt : m < r * m := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr.one_lt hm.pos
    have hp (hm' : 1 < m) : p = m.minFac := least.trans (least_prime_preserved hr hm' hmax)
    have lower (Z : Multiset ℂ) (hZ : AllLetters m Z) (bound : Z.card ≤ 4 * p)
        (zero : Z.sum = 0) : Cycles m Z := by
      by_cases one : m = 1
      · subst m
        exact trivial_alphabet_zero Z hZ zero
      have := hm.pos
      exact ih m lt hm (hp (by omega)) Z hZ bound zero
    by_cases dvd : r ∣ m
    · obtain ⟨Y, split, letters, zero⟩ := split_repeated hr hm.pos dvd hX hz
      have mass := (weight_of_slices Y (fun i => root (r * m) ^ i.val) split).symm.le.trans size
      have cyc (i) := lower _ (letters i) (slice_card_bound Y mass i) (zero i)
      rw [split]
      simpa only [pow_one] using lift_cycles (a := 1) hr.pos hm.pos Y cyc
    · have cop := (hr.coprime_iff_not_dvd).mpr dvd
      obtain ⟨Y, split, letters, same⟩ := split_coprime hr hm.pos cop hX hz
      have mass : (∑ i, (Y i).card) ≤ 4 * p :=
        (weight_of_slices Y (fun i => (root (r * m) ^ m) ^ i.val) split).symm.le.trans size
      have common : ∃ u, ∀ i, Y u ≤ Y i := by
        by_cases one : m = 1
        · let u : Fin r := ⟨0, hr.pos⟩
          refine ⟨u, fun i => le_of_eq ?_⟩
          exact trivial_alphabet_same _ _ (one ▸ letters u) (one ▸ letters i) (same u i)
        have hmin : p = m.minFac := hp (by have := hm.pos; omega)
        have hmax' (q : ℕ) (hq : q.Prime) (hqd : q ∣ m) : q < r := by
          have hle := hmax q hq (dvd_trans hqd (Nat.dvd_mul_left m r))
          exact lt_of_le_of_ne hle (fun he => dvd (he ▸ hqd))
        have pp : p.Prime := hmin ▸ Nat.minFac_prime one
        have pr := hmax' p pp (hmin ▸ Nat.minFac_dvd m)
        have ro := Odd.of_dvd_nat ko (Nat.dvd_mul_right r m)
        exact common_slice hr hm ro hmin pp pr hmax' Y letters same mass
      obtain ⟨u, hu⟩ := common
      rw [split]
      exact subtract_common hr hm.pos Y letters (slice_card_bound Y mass) same u hu lower

/-! ## The lengths and labels of cycles -/

/-- Distinct `p`th powers label the cosets of `μₚ` represented in the list. -/
@[expose]
noncomputable def powerImage (p : ℕ) (X : Multiset ℂ) : Finset ℂ :=
  (X.map (fun z => z ^ p)).toFinset

theorem cycle_entry_power (q : ℕ) (θ : ℂ) (i : Fin q) (hq : 0 < q) :
    (θ * root q ^ i.val) ^ q = θ ^ q := by
  rw [mul_pow, pow_right_comm, (root_primitive q hq.ne').pow_eq_one, one_pow, mul_one]

/-- A translated prime cycle has no repeated letters when the multiplier is nonzero. -/
theorem cycle_entry_injective {p : ℕ} (pp : p.Prime) {θ : ℂ} (nz : θ ≠ 0) :
    Function.Injective (fun i : Fin p => θ * root p ^ i.val) := by
  intro i j eq
  exact Fin.ext ((root_primitive p pp.ne_zero).pow_inj i.isLt j.isLt (mul_left_cancel₀ nz eq))

/-- Membership in a translated prime cycle depends only on the `p`th power. -/
theorem cycle_mem {p : ℕ} (pp : p.Prime) {θ z : ℂ} (nz : θ ≠ 0)
    (eq : z ^ p = θ ^ p) : z ∈ cycleBag p θ := by
  have : NeZero p := ⟨pp.ne_zero⟩
  have h : (z / θ) ^ p = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ nz)]
  obtain ⟨i, hi, e⟩ := (root_primitive p pp.ne_zero).eq_pow_of_pow_eq_one h
  unfold cycleBag rowBag
  refine Multiset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ_val _, ?_⟩
  change θ * root p ^ i = z
  rw [e, mul_comm, div_mul_cancel₀ _ nz]

/-- All entries on a given `p`-cycle have the same `p`th power. -/
theorem cycle_power {p : ℕ} (pp : p.Prime) {θ z : ℂ} (hz : z ∈ cycleBag p θ) :
    z ^ p = θ ^ p := by
  unfold cycleBag rowBag at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact cycle_entry_power _ _ i pp.pos

/-- A whole prime cycle contributes zero to the sum. -/
theorem cycle_sum {q : ℕ} (hp : q.Prime) (θ : ℂ) : (cycleBag q θ).sum = 0 := by
  change (∑ i : Fin q, θ * root q ^ i.val) = 0
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have R := root_primitive q hp.ne_zero
  rw [R.geom_sum_eq_zero hp.one_lt, mul_zero]

/-- For a prime `q ≠ p`, raising a `q`-cycle to the `p`th power leaves
`q` distinct values. -/
theorem distinct_powers {k p q : ℕ} (hk : k ≠ 0) (pp : p.Prime) (qp : q.Prime) (diff : q ≠ p)
    (θ : ℂ) (hθ : IsLetter k θ) : (powerImage p (cycleBag q θ)).card = q := by
  classical
  have nz : θ ≠ 0 := letter_ne_zero hk hθ
  have R := (root_primitive q qp.ne_zero).pow_of_coprime p
    ((Nat.coprime_primes pp qp).mpr (Ne.symm diff))
  have inj : Function.Injective (fun i : Fin q => (θ * root q ^ i.val) ^ p) := by
    intro i j eq
    change (θ * root q ^ i.val) ^ p = (θ * root q ^ j.val) ^ p at eq
    rw [mul_pow, mul_pow, pow_right_comm _ i.val p, pow_right_comm _ j.val p] at eq
    exact Fin.ext (R.pow_inj i.isLt j.isLt (mul_left_cancel₀ (pow_ne_zero _ nz) eq))
  unfold powerImage cycleBag rowBag
  rw [Multiset.map_map, Multiset.toFinset_map]
  simp only [Function.comp_def]
  rw [Finset.card_image_of_injective _ inj]
  simp

private theorem powerImage_mono (p : ℕ) {X Y : Multiset ℂ} (le : X ≤ Y) :
    powerImage p X ⊆ powerImage p Y := by
  classical
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.subset_of_le le ht))

/-- Two translated `p`-cycles, with repetitions allowed. -/
@[expose]
def TwoCycles (k p : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ a b : ℂ, IsLetter k a ∧ IsLetter k b ∧ X = cycleBag p a + cycleBag p b

/-- Four translated `p`-cycles grouped in twos. -/
@[expose]
def FourCycles (k p : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ Y Z, TwoCycles k p Y ∧ TwoCycles k p Z ∧ X = Y + Z

private theorem two_prime_cycles {k p : ℕ} (least : p = k.minFac) (pp : p.Prime) (ko : Odd k)
    {X : Multiset ℂ} (h : Cycles k X) (card : X.card = 2 * p) :
    TwoCycles k p X := by
  have ppos := pp.pos
  cases h with
  | nil => simp at card; omega
  | @cons q a qp qk aroot Y hY =>
    have qodd := Odd.of_dvd_nat ko qk
    have ge := Nat.minFac_le_of_dvd qp.two_le qk
    rw [Multiset.card_add, card_cycleBag] at card
    have ypos : 0 < Y.card := by rcases qodd with ⟨j, hj⟩; omega
    obtain ⟨r, b, rp, rk, broot, rfl⟩ := hY.one_if_short ypos (by omega)
    rw [card_cycleBag] at card
    have gle := Nat.minFac_le_of_dvd rp.two_le rk
    obtain rfl : q = p := by omega
    obtain rfl : r = q := by omega
    exact ⟨a, b, aroot, broot, rfl⟩

/-- At length `4p`, either there are four `p`-cycles or a cycle of length greater
than `2p`. Indeed, removing two shorter odd cycles leaves a positive
even length, which must be at least `2p`. -/
theorem Cycles.four_or_long {k p : ℕ} (ko : Odd k) (pp : p.Prime)
    (least : p = k.minFac) {X : Multiset ℂ} (h : Cycles k X) (mass : X.card = 4 * p) :
    FourCycles k p X ∨ ∃ q θ, q.Prime ∧ IsLetter k θ ∧ 2 * p < q ∧ cycleBag q θ ≤ X := by
  have ppos := pp.pos
  cases h with
  | nil => simp at mass; omega
  | @cons q a qp qk ha Y hY =>
    by_cases large : 2 * p < q
    · exact .inr ⟨q, a, qp, ha, large, le_self_add⟩
    obtain ⟨i, hi⟩ := ko.of_dvd_nat qk
    have low := Nat.minFac_le_of_dvd qp.two_le qk
    rw [Multiset.card_add, card_cycleBag] at mass
    cases hY with
    | nil => simp at mass; omega
    | @cons r b rp rk hb Z hZ =>
      by_cases big : 2 * p < r
      · exact .inr ⟨r, b, rp, hb, big, le_trans le_self_add le_add_self⟩
      obtain ⟨j, hj⟩ := ko.of_dvd_nat rk
      have lower := Nat.minFac_le_of_dvd rp.two_le rk
      rw [Multiset.card_add, card_cycleBag] at mass
      have enough : 2 * p ≤ Z.card := by
        by_contra! short
        obtain ⟨l, hl⟩ := hZ.odd_of_short ko (by omega) (by omega)
        omega
      obtain rfl : q = p := by omega
      obtain rfl : r = q := by omega
      exact .inl ⟨_, Z, ⟨a, b, ha, hb, rfl⟩, two_prime_cycles least pp ko hZ (by omega),
        (add_assoc ..).symm⟩

private theorem slice_property {p : ℕ} (pp : p.Prime) (θ r : ℂ) :
    let part := (cycleBag p θ).filter (fun z => z ^ p = r)
    part.sum = 0 ∧ p ∣ part.card := by
  by_cases e : θ ^ p = r
  · have all : (cycleBag p θ).filter (fun z => z ^ p = r) = cycleBag p θ :=
      Multiset.filter_eq_self.mpr (fun _ hz => (cycle_power pp hz).trans e)
    simp [all, cycle_sum pp]
  · have none : (cycleBag p θ).filter (fun z => z ^ p = r) = 0 :=
      Multiset.filter_eq_nil.mpr (fun _ hz => by rw [cycle_power pp hz]; exact e)
    simp [none]

/-- For an odd alphabet of least prime p, a union of prime cycles of length
4p in total with at most five distinct p-th powers splits into four p-cycles.
A cycle longer than `2p` would use more than five labels. -/
theorem lag_cycles {k p : ℕ} (ko : Odd k) (pp : p.Prime) (least : p = k.minFac)
    (X : Multiset ℂ) (h : Cycles k X) (few : (powerImage p X).card ≤ 5) (mass : X.card = 4 * p) :
    FourCycles k p X := by
  rcases h.four_or_long ko pp least mass with four | ⟨q, θ, qp, ph, big, inc⟩
  · exact four
  have bound := (Finset.card_le_card (powerImage_mono p inc)).trans few
  have p3 := odd_ge_three pp (ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k))
  rw [distinct_powers ko.pos.ne' pp qp (by omega) θ ph] at bound
  omega

/-- Each coset of the prime alphabet contains whole cycles. -/
theorem FourCycles.slices {k p : ℕ} (pp : p.Prime) {X : Multiset ℂ} (h : FourCycles k p X)
    (r : ℂ) :
    let Y := X.filter (fun z => z ^ p = r)
    Y.sum = 0 ∧ p ∣ Y.card := by
  obtain ⟨_, _, ⟨a, b, _, _, rfl⟩, ⟨c, d, _, _, rfl⟩, rfl⟩ := h
  obtain ⟨sa, ca⟩ := slice_property pp a r
  obtain ⟨sb, cb⟩ := slice_property pp b r
  obtain ⟨sc, cc⟩ := slice_property pp c r
  obtain ⟨sd, cd⟩ := slice_property pp d r
  simp only [Multiset.filter_add, Multiset.sum_add, Multiset.card_add, sa, sb, sc, sd,
    zero_add, true_and]
  exact dvd_add (dvd_add ca cb) (dvd_add cc cd)

/-- Adding one to a normalized row gives two cycles of the least prime length. -/
theorem completed_row {I : Type u} [Fintype I] {k p : ℕ} (least : p = k.minFac)
    (pp : p.Prime) (ko : Odd k)
    (n : Fintype.card I = 2 * p - 1) {A : I → ℂ} (hA : IsRow k A)
    (s : rowSum A = -1) :
    TwoCycles k p (1 ::ₘ rowBag A) := by
  let X := (1 : ℂ) ::ₘ rowBag A
  have pos : AllLetters k X := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hb
    · exact one_pow _
    · exact letters_rowBag A hA _ hb
  have h := pp.pos
  have mass : X.card = 2 * p := by simp [X, n]; omega
  have cyc := short_zero_cycles ko least X pos (by omega)
    (by simp [X, show (rowBag A).sum = -1 from s])
  exact two_prime_cycles least pp ko cyc mass

variable {G : Type u} [Group G] [Fintype G]

/-- The entries of the autocorrelation sum at lag `t`, with multiplicities. -/
@[expose]
noncomputable def products (t : G) (W : G → ℂ) : Multiset ℂ :=
  rowBag fun i => W i * star (W (i * t))

/-- Two copies of one complete the pooled products to a vanishing list of length
`4p`, hence a union of prime cycles. -/
theorem corrected_lag {k p : ℕ} (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (n : Fintype.card G = 2 * p - 1) {A B : G → ℂ}
    (hA : IsRow k A) (hB : IsRow k B) (pair : LagEquations A B) {t : G} (ht : t ≠ 1) :
    let X := products t A + products t B + {1, 1}
    X.card = 4 * p ∧ Cycles k X := by
  let X := products t A + products t B + {1, 1}
  have legal : AllLetters k X := by
    intro z hz
    rcases Multiset.mem_add.mp hz with h | h
    · rcases Multiset.mem_add.mp h with h | h
      · exact letters_rowBag _ (fun i => letter_product_star (hA i) (hA (i * t))) z h
      · exact letters_rowBag _ (fun i => letter_product_star (hB i) (hB (i * t))) z h
    · simp at h
      simp [h, IsLetter, roots]
  have low := pp.pos
  have mass : X.card = 4 * p := by simp [X, products, n]; omega
  refine ⟨mass, short_zero_cycles ko least X legal mass.le ?_⟩
  unfold X
  rw [Multiset.sum_add, Multiset.sum_add]
  change autocorrelation A t + autocorrelation B t + _ = 0
  rw [pair t ht]
  norm_num

end ConductorDescent.Boundary
