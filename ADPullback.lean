module

public import ADPiece
public import ADCharacters
public import ADImage
import Mathlib.Algebra.Polynomial.Roots

/-!
# Pulling a constant rectangle back to the ambient groups

The lifting step of Section 5. The descent produces pieces `u` on `H` and `v` on `K`, dominated
by the original laws after translation by `x` and `y` with a loss of `b` bits. It then finds a
constant rectangle for the induced perfect pairing on `H/(H ∩ K^⊥) × K/(K ∩ H^⊥)`. Preimages of
the two cosets give cosets of `G` and `D`. On them the pairing equals a constant times two
direction phases, `z ↦ e z y` on the first side and `w ↦ e x w` on the second. Both phases take
values among the `q`-th roots of unity, so keeping the most frequent value on each side loses at
most `log₂ q` further bits (`exists_phase_subcoset`).
-/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- **Most frequent phase.** Let `χ` be a multiplicative phase on `G` whose values are `q`-th
roots of unity. Every coset `x₀ + A` contains a subcoset `x' + A'` on which `χ` is constant and
which carries at least a `1/q` share of the mass of `x₀ + A`. -/
theorem exists_phase_subcoset {G : Type} [Fintype G] [AddCommGroup G] (p : Law G) {χ : G → ℂ}
    (hmul : ∀ z z', χ (z + z') = χ z * χ z') {q : ℕ} (hq : 0 < q) (hpow : ∀ z, χ z ^ q = 1)
    (A : AddSubgroup G) (x₀ : G) :
    ∃ (A' : AddSubgroup G) (x' : G), A' ≤ A ∧ x' - x₀ ∈ A ∧
      cosetMass p A x₀ ≤ q * cosetMass p A' x' ∧ ∀ z, z - x' ∈ A' → χ z = χ x' := by
  have hne : ∀ z, χ z ≠ 0 := fun z h => by
    have h1 := hpow z
    rw [h, zero_pow hq.ne'] at h1
    exact zero_ne_one h1
  have h0 : χ 0 = 1 := by
    have h := hmul 0 0
    rw [add_zero] at h
    exact mul_left_cancel₀ (hne 0) (h.symm.trans (mul_one _).symm)
  let N : AddSubgroup G :=
    { carrier := {z | χ z = 1}
      zero_mem' := h0
      add_mem' := fun {a c} (ha : χ a = 1) (hc : χ c = 1) =>
        show χ (a + c) = 1 by rw [hmul, ha, hc, mul_one]
      neg_mem' := fun {a} (ha : χ a = 1) => show χ (-a) = 1 by
        have h := hmul a (-a)
        rw [add_neg_cancel, h0, ha, one_mul] at h
        exact h.symm }
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set R := Polynomial.nthRootsFinset q (1 : ℂ) with hR
  have hR_mem : ∀ z, χ z ∈ R := fun z => (Polynomial.mem_nthRootsFinset hq 1).2 (hpow z)
  have hRcard : R.card ≤ q := by
    rw [hR, Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  let m : ℂ → ℝ := fun ζ => ∑ z, if z - x₀ ∈ A ∧ χ z = ζ then p.mass z else 0
  have hsum : ∑ ζ ∈ R, m ζ = cosetMass p A x₀ := by
    simp only [m, cosetMass]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z - x₀ ∈ A <;> simp [hz, hR_mem z]
  have hcm := cosetMass_nonneg p A x₀
  obtain ⟨ζ, -, hζ⟩ : ∃ ζ ∈ R, cosetMass p A x₀ / q ≤ m ζ := by
    apply Finset.exists_le_of_sum_le ⟨χ x₀, hR_mem x₀⟩
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    calc (R.card : ℝ) * (cosetMass p A x₀ / q) ≤ q * (cosetMass p A x₀ / q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) (div_nonneg hcm hqR.le)
      _ = cosetMass p A x₀ := mul_div_cancel₀ _ hqR.ne'
  have hζ' : cosetMass p A x₀ ≤ q * m ζ := by
    have h := mul_le_mul_of_nonneg_left hζ hqR.le
    rwa [mul_div_cancel₀ _ hqR.ne'] at h
  by_cases hex : ∃ z₁, z₁ - x₀ ∈ A ∧ χ z₁ = ζ
  · obtain ⟨z₁, hz₁A, hz₁χ⟩ := hex
    have hiff : ∀ z, z - z₁ ∈ A ⊓ N ↔ z - x₀ ∈ A ∧ χ z = ζ := by
      intro z
      rw [AddSubgroup.mem_inf]
      have hχz : χ z = χ (z - z₁) * χ z₁ := by rw [← hmul, sub_add_cancel]
      constructor
      · rintro ⟨h1, h2⟩
        have h2' : χ (z - z₁) = 1 := h2
        refine ⟨?_, by rw [hχz, h2', one_mul, hz₁χ]⟩
        have h3 := A.add_mem h1 hz₁A
        rwa [sub_add_sub_cancel] at h3
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · have h3 := A.sub_mem h1 hz₁A
          rwa [sub_sub_sub_cancel_right] at h3
        · have h3 : χ (z - z₁) * χ z₁ = 1 * χ z₁ := by rw [← hχz, one_mul, h2, hz₁χ]
          exact mul_right_cancel₀ (hne z₁) h3
    have hm : cosetMass p (A ⊓ N) z₁ = m ζ := by
      simp only [cosetMass, m]
      exact Finset.sum_congr rfl fun z _ => if_congr (hiff z) rfl rfl
    refine ⟨A ⊓ N, z₁, inf_le_left, hz₁A, by rw [hm]; exact hζ', fun z hz => ?_⟩
    rw [((hiff z).1 hz).2, hz₁χ]
  · have hm0 : m ζ = 0 :=
      Finset.sum_eq_zero fun z _ => ite_eq_right_iff.2 fun h => absurd ⟨z, h⟩ hex
    refine ⟨⊥, x₀, bot_le, by rw [sub_self]; exact A.zero_mem, ?_, fun z hz => ?_⟩
    · rw [hm0, mul_zero] at hζ'
      exact hζ'.trans (mul_nonneg hqR.le (cosetMass_nonneg p ⊥ x₀))
    · rw [AddSubgroup.mem_bot, sub_eq_zero] at hz
      rw [hz]

/-- **Lifting a coset of a piece.** If `c u ≤ p (x + ·)` on `H`, then `c` times the `u`-mass of
a coset `z₀ + A'` of `H` is at most the `p`-mass of the coset `x + z₀ + A'` of `G`. -/
theorem cosetMass_lift {G : Type} [Fintype G] [AddCommGroup G] (p : Law G) (H : AddSubgroup G)
    (x : G) (u : Law H) {c : ℝ} (hp : ∀ z : H, c * u.mass z ≤ p.mass (x + z))
    (A' : AddSubgroup H) (z₀ : H) :
    c * cosetMass u A' z₀ ≤ cosetMass p (A'.map H.subtype) (x + z₀) := by
  rw [cosetMass_translate, cosetMass_translate, Finset.mul_sum]
  calc ∑ a : A', c * u.mass (z₀ + a) ≤ ∑ a : A', p.mass (x + ((z₀ + a : H) : G)) :=
        Finset.sum_le_sum fun a _ => hp _
    _ = ∑ a : A'.map H.subtype, p.mass (x + z₀ + a) :=
        Fintype.sum_equiv (A'.equivMapOfInjective H.subtype H.subtype_injective) _ _
          (fun a => by simp [add_assoc])

/-- **Pulling a rectangle back** (Section 5). Suppose `u` on `H` and `v` on `K` are dominated by
`p` and `r` after translation by `x` and `y`, with a loss of `b` bits. A constant rectangle at
loss `L` for the induced pairing on `H/(H ∩ K^⊥) × K/(K ∩ H^⊥)` gives a constant rectangle for
`e` at loss `b + L + log₂ q`. The extra `log₂ q` bits fix the two direction phases. -/
theorem pullback_rectangle {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]
    {q : ℕ} (hq : 2 ≤ q) (kill : ∀ z : G, q • z = 0) {e : G → D → ℂ} (he : perfect e)
    (p : Law G) (r : Law D) (H : AddSubgroup G) (K : AddSubgroup D) (x : G) (y : D)
    (u : Law H) (v : Law K) (b L : ℝ)
    (hp : ∀ z : H, (2 : ℝ) ^ (-b) * u.mass z ≤ p.mass (x + z))
    (hr : ∀ w : K, (2 : ℝ) ^ (-b) * v.mass w ≤ r.mass (y + w))
    (hrect : rectangle (imageLaw u (QuotientAddGroup.mk' ((he.annLeft K).addSubgroupOf H)))
      (imageLaw v (QuotientAddGroup.mk' ((he.annRight H).addSubgroupOf K)))
      (he.quotPairing H K) L) :
    rectangle p r e (b + L + bits q) := by
  obtain ⟨A, B, a₀, b₀, hA, hB, hc⟩ := hrect
  obtain ⟨z₀, rfl⟩ := QuotientAddGroup.mk'_surjective ((he.annLeft K).addSubgroupOf H) a₀
  obtain ⟨w₀, rfl⟩ := QuotientAddGroup.mk'_surjective ((he.annRight H).addSubgroupOf K) b₀
  rw [cosetMass_image] at hA hB
  have hπ₁s : ∀ s : H, QuotientAddGroup.mk' ((he.annLeft K).addSubgroupOf H) s = s :=
    QuotientAddGroup.mk'_apply _
  have hπ₂s : ∀ t : K, QuotientAddGroup.mk' ((he.annRight H).addSubgroupOf K) t = t :=
    QuotientAddGroup.mk'_apply _
  generalize QuotientAddGroup.mk' ((he.annLeft K).addSubgroupOf H) = π₁ at hA hc hπ₁s
  generalize QuotientAddGroup.mk' ((he.annRight H).addSubgroupOf K) = π₂ at hB hc hπ₂s
  set A₁ := (A.comap π₁).map H.subtype with hA₁
  set B₁ := (B.comap π₂).map K.subtype with hB₁
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h2b : (0 : ℝ) ≤ 2 ^ (-b) := by positivity
  have hlift₁ := cosetMass_lift p H x u hp (A.comap π₁) z₀
  have hlift₂ := cosetMass_lift r K y v hr (B.comap π₂) w₀
  obtain ⟨A₂, x₂, hA₂, hx₂, hmass₁, hconst₁⟩ := exists_phase_subcoset p
    (χ := fun z => e z y) (fun z z' => he.add_left z z' y) hq0
    (fun z => he.pow_eq_one kill z y) A₁ (x + z₀)
  obtain ⟨B₂, y₂, hB₂, hy₂, hmass₂, hconst₂⟩ := exists_phase_subcoset r
    (χ := fun w => e x w) (fun w w' => he.add_right x w w') hq0
    (fun w => he.pow_eq_one kill x w) B₁ (y + w₀)
  -- On the lifted cosets the pairing is a constant times the two direction phases.
  have key : ∀ z w, z - (x + z₀) ∈ A₁ → w - (y + w₀) ∈ B₁ →
      e z w * e x y = e z y * e x w * he.quotPairing H K (π₁ z₀) (π₂ w₀) := by
    intro z w hz hw
    obtain ⟨a, ha, hae⟩ := AddSubgroup.mem_map.1 hz
    obtain ⟨c, hc', hce⟩ := AddSubgroup.mem_map.1 hw
    have hzs : z = x + ((z₀ + a : H) : G) := by
      rw [AddSubgroup.coe_add, show ((a : H) : G) = z - (x + z₀) from hae]
      abel
    have hwt : w = y + ((w₀ + c : K) : D) := by
      rw [AddSubgroup.coe_add, show ((c : K) : D) = w - (y + w₀) from hce]
      abel
    have hst : e ((z₀ + a : H) : G) ((w₀ + c : K) : D) =
        he.quotPairing H K (π₁ z₀) (π₂ w₀) := by
      rw [← he.quotPairing_mk H K (z₀ + a) (w₀ + c), ← hπ₁s, ← hπ₂s]
      apply hc
      · rw [map_add, add_sub_cancel_left]
        exact AddSubgroup.mem_comap.1 ha
      · rw [map_add, add_sub_cancel_left]
        exact AddSubgroup.mem_comap.1 hc'
    subst hzs hwt
    rw [he.add_add, he.add_left, he.add_right, hst]
    ring
  have hin₁ : ∀ z, z - x₂ ∈ A₂ → z - (x + z₀) ∈ A₁ := fun z hz => by
    have h := A₁.add_mem (hA₂ hz) hx₂
    rwa [sub_add_sub_cancel] at h
  have hin₂ : ∀ w, w - y₂ ∈ B₂ → w - (y + w₀) ∈ B₁ := fun w hw => by
    have h := B₁.add_mem (hB₂ hw) hy₂
    rwa [sub_add_sub_cancel] at h
  have hexp : (2 : ℝ) ^ (-(b + L + bits q)) = 2 ^ (-b) * 2 ^ (-L) * (q : ℝ)⁻¹ := by
    rw [neg_add, neg_add, Real.rpow_add two_pos, Real.rpow_add two_pos, two_rpow_neg_bits hqR]
  refine ⟨A₂, B₂, x₂, y₂, ?_, ?_, fun z w hz hw => ?_⟩
  · rw [hexp, ← div_eq_mul_inv, div_le_iff₀ hqR, mul_comm (cosetMass p A₂ x₂)]
    calc (2 : ℝ) ^ (-b) * 2 ^ (-L) ≤ 2 ^ (-b) * cosetMass u (A.comap π₁) z₀ :=
          mul_le_mul_of_nonneg_left hA h2b
      _ ≤ cosetMass p A₁ (x + z₀) := hlift₁
      _ ≤ q * cosetMass p A₂ x₂ := hmass₁
  · rw [hexp, ← div_eq_mul_inv, div_le_iff₀ hqR, mul_comm (cosetMass r B₂ y₂)]
    calc (2 : ℝ) ^ (-b) * 2 ^ (-L) ≤ 2 ^ (-b) * cosetMass v (B.comap π₂) w₀ :=
          mul_le_mul_of_nonneg_left hB h2b
      _ ≤ cosetMass r B₁ (y + w₀) := hlift₂
      _ ≤ q * cosetMass r B₂ y₂ := hmass₂
  · have h1 := key z w (hin₁ z hz) (hin₂ w hw)
    have h2 := key x₂ y₂ (hin₁ x₂ (by rw [sub_self]; exact A₂.zero_mem))
      (hin₂ y₂ (by rw [sub_self]; exact B₂.zero_mem))
    have hz' : e z y = e x₂ y := hconst₁ z hz
    have hw' : e x w = e x y₂ := hconst₂ w hw
    rw [hz', hw'] at h1
    exact mul_right_cancel₀ (he.ne_zero x y) (h1.trans h2.symm)

end ApproximateDuality
