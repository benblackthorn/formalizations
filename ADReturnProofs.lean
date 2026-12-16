module

public import ApproximateDuality
import ADBlocks
import ADWalsh

/-! # Proofs: conditioning on a return, and integer lifts of the binary inner product

Each statement of `ApproximateDuality` is proved by a theorem `*_verified` whose type is the
statement itself. The laws quantified there through mass equations are identified with the
return and uniform laws of the development (`returnLaw`, `differenceLaw`, `uniformLaw`), and
the proofs reuse `ApproximateDuality.walsh`, `pushMass_returnLaw_blockSum`,
`recordEntropy_blockSum_le`, `recordEntropy_form_le`, `sum_productMass_box` and
`rect_of_compression`. All logarithms are in bits.
-/

public section
noncomputable section

namespace ApproximateDuality.Return

open Classical

/-! ## Identifying laws given by mass equations -/

/-- The return probability of independent differences, written out as the convolution
`(μ_1 * ⋯ * μ_t)(0)` of the difference laws. -/
private theorem returnMass_difference_eq {G : Type} [Fintype G] [AddCommGroup G] (t : ℕ)
    (p : Fin t → Law G) :
    returnMass (fun j => differenceLaw (p j)) =
      ∑ w : Fin t → G, if ∑ j, w j = 0 then
        ∏ j, ∑ x, (p j).mass x * (p j).mass (x - w j) else 0 := by
  have hpos := returnMass_difference_pos p
  have htot := (returnLaw (fun j => differenceLaw (p j)) hpos).total
  simp only [returnLaw_mass, productMass_eq, differenceLaw_mass, div_eq_mul_inv,
    ← Finset.sum_mul] at htot
  exact ((mul_inv_eq_one₀ hpos.ne').mp htot).symm

/-- A law with the mass equation of the conditioned return of independent differences is the
return law of the development. -/
private theorem eq_returnLaw_difference {G : Type} [Fintype G] [AddCommGroup G] (t : ℕ)
    (p : Fin t → Law G) (ν : Law (Fin t → G))
    (hν : ∀ z, ν.mass z = (if ∑ j, z j = 0 then
      ∏ j, ∑ x, (p j).mass x * (p j).mass (x - z j) else 0) /
        ∑ w : Fin t → G, if ∑ j, w j = 0 then
          ∏ j, ∑ x, (p j).mass x * (p j).mass (x - w j) else 0) :
    ν = returnLaw (fun j => differenceLaw (p j)) (returnMass_difference_pos p) :=
  Tuple.law_ext fun z => by
    rw [hν, returnLaw_mass, productMass_eq, returnMass_difference_eq]
    simp only [differenceLaw_mass]

/-! ## The claim `walsh` -/

/-- The claim `walsh`, from `ApproximateDuality.walsh` (Theorem 7.1 with `u = n/2`). -/
theorem walsh_verified : walsh := by
  intro ρ hρ hρ1
  obtain ⟨c, hc, hW⟩ := ApproximateDuality.walsh ρ hρ hρ1
  refine ⟨c, hc, fun n u hu M hM ⟨s, t, hagree⟩ => hW n M hM ⟨s, t, ?_⟩⟩
  have hmass : ∀ x, (uniformLaw (Finset.univ : Finset (Fin n → ZMod 2))
      Finset.univ_nonempty).mass x = u.mass x := fun x => by
    rw [uniformLaw_mass, hu]
    simp
  simpa only [hmass] using hagree

/-! ## Equation `low` -/

/-- Equation `low`. The law of a block sum after the return is `P(x) Q(-x) / ρ`
(`pushMass_returnLaw_blockSum`), `Q` is symmetric for differences, the exact identity
`H(R) = d - D(R‖P) - D(R‖Q)` follows by expanding logarithms, `H(R) ≤ d` is
`recordEntropy_blockSum_le`, and the form bounds are `recordEntropy_form_le` and
`mean_recordEntropy_form_le`. -/
theorem low_verified : low := by
  intro G _ _ t p μ' ρ d ν hν
  set μ : Fin t → Law G := fun j => differenceLaw (p j) with hμ
  have hpos : 0 < returnMass μ := returnMass_difference_pos p
  have hρ : returnMass μ = ρ := returnMass_difference_eq t p
  have hρpos : 0 < ρ := hρ ▸ hpos
  have hνeq : ν = returnLaw μ hpos := eq_returnLaw_difference t p ν hν
  subst hνeq
  refine ⟨fun A => ?_, fun q hq => ⟨fun c => ?_, ?_⟩⟩
  · intro P Q R
    have hblk : ∀ (B : Finset (Fin t)) (z : Fin t → G),
        blockSum (fun j => j ∈ B) z = ∑ j ∈ B, z j := by
      intro B z
      unfold blockSum
      rw [← Finset.sum_subset (Finset.subset_univ B) fun j _ hj => by simp [hj]]
      exact Finset.sum_congr rfl fun j hj => by simp [hj]
    have hblkc : ∀ z : Fin t → G, blockSum (fun j => ¬ j ∈ A) z = ∑ j ∈ Aᶜ, z j := by
      intro z
      rw [← hblk Aᶜ z]
      congr 1
      funext j
      exact propext Finset.mem_compl.symm
    have hsym : ∀ j (z : G), μ' j (-z) = μ' j z := by
      intro j z
      show ∑ y, (p j).mass y * (p j).mass (y - -z) = ∑ y, (p j).mass y * (p j).mass (y - z)
      rw [← Equiv.sum_comp (Equiv.subRight z)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Equiv.subRight_apply, sub_neg_eq_add, sub_add_cancel]
      ring
    have hneg : ∀ (B : Finset (Fin t)) (x : G),
        (∑ w : Fin t → G, if ∑ j ∈ B, w j = -x then ∏ j, μ' j (w j) else 0) =
          ∑ w : Fin t → G, if ∑ j ∈ B, w j = x then ∏ j, μ' j (w j) else 0 := by
      intro B x
      rw [← Equiv.sum_comp (Equiv.neg (Fin t → G))]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.neg_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_inj, hsym]
    have hP : ∀ x, pushMass (productLaw μ) (blockSum fun j => j ∈ A) x = P x := fun x => by
      rw [pushMass_eq]
      simp only [productLaw_mass, productMass_eq, hblk, hμ, differenceLaw_mass]
      rfl
    have hQ : ∀ x, pushMass (productLaw μ) (blockSum fun j => ¬ j ∈ A) x = Q x := fun x => by
      rw [pushMass_eq]
      simp only [productLaw_mass, productMass_eq, hblkc, hμ, differenceLaw_mass]
      rfl
    have hR : ∀ x, pushMass (returnLaw μ hpos) (blockSum fun j => j ∈ A) x = R x :=
      fun x => by
        rw [pushMass_eq]
        simp only [hblk]
        rfl
    have hkey : ∀ x, R x = P x * Q x / ρ := fun x => by
      rw [← hR, pushMass_returnLaw_blockSum μ hpos (fun j => j ∈ A) x, hP, hQ, hρ,
        show Q (-x) = Q x from hneg Aᶜ x]
    have hRsum : ∑ x, R x = 1 := by
      simp only [← hR]
      exact sum_pushMass _ _
    have h2d : (2 : ℝ) ^ d = ρ⁻¹ := two_rpow_neg_bits hρpos
    refine ⟨fun x => hneg A x, fun x => hneg Aᶜ x, fun x => ?_, ?_, ?_⟩
    · rw [hkey, h2d]
      ring
    · have hterm : ∀ x, R x * bits (R x) = R x * bits ρ + R x * (bits (R x) - bits (P x)) +
          R x * (bits (R x) - bits (Q x)) := fun x => by
        have hR0 : 0 ≤ R x := by
          rw [← hR]
          exact pushMass_nonneg _ _ _
        rcases hR0.eq_or_lt with h0 | h0
        · rw [← h0]
          ring
        · have hpq : P x * Q x = ρ * R x := by
            rw [hkey]
            field_simp
          have hpq0 : 0 < P x * Q x := by
            rw [hpq]
            exact mul_pos hρpos h0
          have hp : P x ≠ 0 := fun h' => by simp [h'] at hpq0
          have hq : Q x ≠ 0 := fun h' => by simp [h'] at hpq0
          have hbits : bits (P x) + bits (Q x) = bits ρ + bits (R x) := by
            rw [← bits_mul hp hq, hpq, bits_mul hρpos.ne' h0.ne']
          linear_combination (R x) * hbits
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hRsum, one_mul]
      simp only [d]
      ring
    · have h := recordEntropy_blockSum_le μ hpos (fun j => j ∈ A)
      rw [recordEntropy_comp, hρ] at h
      simp only [hR] at h
      exact h
  · have h := recordEntropy_form_le μ hpos q hq c
    rw [hρ] at h
    exact h
  · have h := mean_recordEntropy_form_le q t hq μ hpos
    rw [hρ] at h
    exact h

/-! ## The record cost -/

/-- The record cost. The divergence of the conditioned law at a record from the original
product law is `-log(ρ ν(L = l))`; its mean is `d + H(L)`; and it is at least the negative log
of the original product probability of any coset restrictions on a subset of the entries, as
the box of those cosets has that probability (`sum_productMass_box`). -/
theorem recordCost_verified : recordCost := by
  intro G _ _ t μ orig ρ ν hν α L m D
  have horig : ∀ w, 0 ≤ orig w := fun w => Finset.prod_nonneg fun j _ => (μ j).nonneg _
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun w _ => by split_ifs <;> simp [horig w]
  have hρ : 0 < ρ := by
    rcases hρ0.eq_or_lt with h | h
    · exfalso
      have htot := ν.total
      simp only [hν, ← h, div_zero, Finset.sum_const_zero] at htot
      exact zero_ne_one htot
    · exact h
  have hsupp : ∀ w, 0 < ν.mass w → ρ * ν.mass w = orig w := fun w hw => by
    rw [hν] at hw ⊢
    by_cases hs : ∑ j, w j = 0
    · rw [ite_eq_left hs]
      field_simp
    · rw [ite_eq_right hs, zero_div] at hw
      exact absurd hw (lt_irrefl 0)
  have hD : ∀ l, 0 < m l → D l = -bits (ρ * m l) := by
    intro l hl
    have hterm : ∀ w, (if L w = l then ν.mass w else 0) / m l *
        (bits ((if L w = l then ν.mass w else 0) / m l) - bits (orig w)) =
        (if L w = l then ν.mass w else 0) * ((m l)⁻¹ * -bits (ρ * m l)) := by
      intro w
      by_cases hLw : L w = l
      · rw [ite_eq_left hLw]
        rcases (ν.nonneg w).eq_or_lt with h0 | h0
        · rw [← h0]
          simp
        · rw [← hsupp w h0, bits_div h0 hl, bits_mul hρ.ne' h0.ne', bits_mul hρ.ne' hl.ne']
          ring
      · simp [hLw]
    simp only [D]
    rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.sum_mul]
    change m l * ((m l)⁻¹ * -bits (ρ * m l)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  have hm_pos : ∀ z, 0 < ν.mass z → 0 < m (L z) := fun z hz => by
    have := Finset.single_le_sum (s := Finset.univ)
      (f := fun w => if L w = L z then ν.mass w else 0)
      (fun w _ => by split_ifs <;> simp [ν.nonneg w]) (Finset.mem_univ z)
    simp only at this
    exact lt_of_lt_of_le hz this
  have havg : ∑ z, ν.mass z * D (L z) =
      -bits ρ + recordEntropy ν (fun z w => L z = L w) := by
    have hpt : ∀ z, ν.mass z * D (L z) = ν.mass z * -bits ρ +
        -(ν.mass z * bits (∑ w, if L z = L w then ν.mass w else 0)) := by
      intro z
      rcases (ν.nonneg z).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · have hmz := hm_pos z h0
        have hcl : (∑ w, if L z = L w then ν.mass w else 0) = m (L z) :=
          Finset.sum_congr rfl fun w _ => if_congr eq_comm rfl rfl
        rw [hD (L z) hmz, hcl, bits_mul hρ.ne' hmz.ne']
        ring
    unfold recordEntropy
    rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_add_distrib, ← Finset.sum_mul,
      ν.total, one_mul, Finset.sum_neg_distrib]
  refine ⟨hD, havg, fun l hl B S x hbox => ?_⟩
  have hbnn : ∀ w : Fin t → G,
      0 ≤ if ∀ j ∈ S, w j - x j ∈ B then ∏ j, (μ j).mass (w j) else 0 := fun w => by
    split_ifs
    · exact horig w
    · exact le_rfl
  have hprod : (∑ w : Fin t → G, if ∀ j ∈ S, w j - x j ∈ B then ∏ j, (μ j).mass (w j) else 0) =
      ∏ j ∈ S, cosetMass (μ j) B (x j) := by
    have h := sum_productMass_box μ B (fun j => j ∈ S) x
    simp only [productMass_eq] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact Finset.sum_congr rfl fun w _ =>
        if_congr (forall_congr' fun j => imp_congr_right fun _ => sub_mem_comm_iff) rfl rfl
    · rw [← Finset.prod_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]]
      exact Finset.prod_congr rfl fun j hj => by simp [hj]
  have hle : ρ * m l ≤ ∏ j ∈ S, cosetMass (μ j) B (x j) := by
    rw [← hprod]
    change ρ * ∑ w, (if L w = l then ν.mass w else 0) ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hLw : L w = l
    · rw [ite_eq_left hLw]
      rcases (ν.nonneg w).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact hbnn w
      · rw [ite_eq_left (hbox w hLw h0)]
        exact (hsupp w h0).le
    · rw [ite_eq_right hLw, mul_zero]
      exact hbnn w
  rw [hD l hl]
  exact neg_le_neg (bits_le_bits (mul_pos hρ hl) hle)

/-! ## Equation `rect` -/

/-- Equation `rect`, from `rect_of_compression` with Theorem 2.1 (`compression_holds`). The
cost `d` of the statement is the collision entropy of the sum (`returnMass_difference`). -/
theorem rect_verified : rect := by
  obtain ⟨C, hC, hR⟩ := rect_of_compression compression_holds
  refine ⟨C, hC, fun q t hq ht F _ _ hF p η hη0 hη1 => ?_⟩
  intro μ ρ d ν hν
  have hd : d = -bits (∑ z, (sumMass p z) ^ 2) := by
    simp only [d, ρ, μ]
    rw [← returnMass_difference_eq, returnMass_difference]
  have hν' := eq_returnLaw_difference t p ν hν
  subst hν'
  obtain ⟨B, h1, h2, h3⟩ := hR q t hq ht F hF p η hη0 hη1
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hd]
    exact h1
  · rw [hd]
    exact h2
  · rw [hd]
    exact h3

end ApproximateDuality.Return
