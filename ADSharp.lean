module

public import ADBinary
import ADLarge

/-! # Sharpness of Theorem 1.1

Section 5 (Sharpness). Independent Bernoulli coordinates of parameter `θ = √(h/n)/4` on both
sides have inner-product bias at least `2^(-h)`, yet every constant rectangle loses at least
`√(nh)/8` bits on some side. For sets, the words of weight `⌊√n/3⌋` have bias at least `7/9`,
yet every constant rectangle keeps at most a `2^(1 - ⌊√n/3⌋)` fraction of them on one side.

The bounds on affine spaces fix the free coordinates first. We use an information set of a
subgroup `H`: a set `I` of coordinates on which projection is injective on `H`, such that `H`
contains a vector restricting to each unit vector of `I`. Then `|H| = 2^|I|`, and for a constant
rectangle the complement of `I` determines the vectors of the orthogonal side. -/

public section
noncomputable section

namespace ApproximateDuality

/-! ## Bernoulli coordinates -/

/-- Mass of one Bernoulli coordinate: `1` with probability `θ` and `0` otherwise. -/
def bitMass (θ : ℝ) (a : ZMod 2) : ℝ := if a = 0 then 1 - θ else θ

/-- A sum over a binary residue has two terms. -/
theorem sum_zmod_two {M : Type} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- A zero coordinate has mass `1 - θ`. -/
theorem bitMass_zero (θ : ℝ) : bitMass θ 0 = 1 - θ := by
  simp [bitMass]

/-- A one coordinate has mass `θ`. -/
theorem bitMass_one (θ : ℝ) : bitMass θ 1 = θ := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [bitMass, h1]

/-- One Bernoulli coordinate has total mass one. -/
theorem sum_bitMass (θ : ℝ) : ∑ a, bitMass θ a = 1 := by
  rw [sum_zmod_two, bitMass_zero, bitMass_one]
  ring

/-- Bernoulli masses are nonnegative for `0 ≤ θ ≤ 1`. -/
theorem bitMass_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a : ZMod 2) : 0 ≤ bitMass θ a := by
  unfold bitMass
  split_ifs <;> linarith

/-- For `θ ≤ 1/2` the most likely bit has mass `1 - θ`. -/
theorem bitMass_le {θ : ℝ} (hθ : θ ≤ 1 / 2) (a : ZMod 2) : bitMass θ a ≤ 1 - θ := by
  unfold bitMass
  split_ifs <;> linarith

/-- The law of `n` independent Bernoulli coordinates of parameter `θ`. -/
def bernoulliLaw (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Law (Fin n → ZMod 2) where
  mass x := ∏ i, bitMass θ (x i)
  nonneg x := Finset.prod_nonneg fun i _ => bitMass_nonneg h0 h1 (x i)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) => bitMass θ a)]
    simp [sum_bitMass]

/-- The mass of the Bernoulli law. -/
theorem bernoulliLaw_mass (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : Fin n → ZMod 2) :
    (bernoulliLaw n θ h0 h1).mass x = ∏ i, bitMass θ (x i) := by
  simp only [bernoulliLaw]

/-! ## The Bernoulli bias -/

/-- The real sign of a binary residue is a character. -/
theorem realSign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℝ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [h11, h1]

/-- The sign of a sum of binary residues is the product of their signs. -/
theorem realSign_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    (if ∑ i ∈ s, f i = 0 then (1 : ℝ) else -1) = ∏ i ∈ s, (if f i = 0 then 1 else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, realSign_add, ih]

/-- The inner-product sign factors over coordinates. -/
theorem realSign_dot {n : ℕ} (x y : Fin n → ZMod 2) :
    (if dot x y = 0 then (1 : ℝ) else -1) = ∏ i, (if x i * y i = 0 then 1 else -1) :=
  realSign_sum _ _

/-- Independent Bernoulli vectors of parameter `θ` have inner-product bias `(1 - 2θ²)^n`. -/
theorem bernoulli_bias {n : ℕ} {θ : ℝ} (p r : Law (Fin n → ZMod 2))
    (hp : ∀ x, p.mass x = ∏ i, bitMass θ (x i)) (hr : ∀ y, r.mass y = ∏ i, bitMass θ (y i)) :
    ∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1) = (1 - 2 * θ ^ 2) ^ n := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have inner : ∀ x : Fin n → ZMod 2, ∑ y, r.mass y * (if dot x y = 0 then (1 : ℝ) else -1) =
      ∏ i, (if x i = 0 then (1 : ℝ) else 1 - 2 * θ) := by
    intro x
    simp only [hr, realSign_dot, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
      (fun i (b : ZMod 2) => bitMass θ b * (if x i * b = 0 then (1 : ℝ) else -1))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sum_zmod_two, bitMass_zero, bitMass_one]
    rcases zmod_two_eq_zero_or_one (x i) with h | h
    · simp [h]
    · simp only [h, h1, one_mul, ↓reduceIte]
      ring
  calc ∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then (1 : ℝ) else -1)
      = ∑ x, p.mass x * ∑ y, r.mass y * (if dot x y = 0 then (1 : ℝ) else -1) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ x : Fin n → ZMod 2, ∏ i, bitMass θ (x i) * (if x i = 0 then (1 : ℝ) else 1 - 2 * θ) := by
        simp only [inner, hp, ← Finset.prod_mul_distrib]
    _ = ∏ _i : Fin n, ∑ a, bitMass θ a * (if a = 0 then (1 : ℝ) else 1 - 2 * θ) :=
        (Fintype.prod_sum fun _ a => bitMass θ a * (if a = 0 then (1 : ℝ) else 1 - 2 * θ)).symm
    _ = (1 - 2 * θ ^ 2) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_zmod_two, bitMass_zero,
          bitMass_one]
        simp only [h1, ↓reduceIte]
        ring

/-- `e^(-t) ≤ 1 - t/2` for `0 ≤ t ≤ 1`. -/
theorem exp_neg_le_one_sub_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have hpos : 0 < 1 + t := by linarith
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ hpos (by linarith [Real.add_one_le_exp t])
    _ ≤ 1 - t / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith

/-- `log 2 ≥ 1/4`, from `log x ≥ 1 - 1/x`. -/
theorem quarter_le_log_two : 1 / 4 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
  norm_num at h
  linarith

/-- At `θ = √(h/n)/4` with `0 ≤ h ≤ n`, the Bernoulli bias `(1 - 2θ²)^n` is at least `2^(-h)`. -/
theorem two_rpow_neg_le_sharp_bias {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (h0 : 0 ≤ h) (hhn : h ≤ n) :
    (2 : ℝ) ^ (-h) ≤ (1 - 2 * (Real.sqrt (h / n) / 4) ^ 2) ^ n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (Real.sqrt (h / n) / 4) ^ 2 = h / n / 16 := by
    rw [div_pow, Real.sq_sqrt (div_nonneg h0 hnpos.le)]
    norm_num
  rw [hsq]
  have ht0 : 0 ≤ h / n / 4 := by positivity
  have ht1 : h / n / 4 ≤ 1 := by
    rw [div_div, div_le_one (by positivity)]
    linarith
  have hbase : Real.exp (-(h / n / 4)) ≤ 1 - 2 * (h / n / 16) := by
    calc Real.exp (-(h / n / 4)) ≤ 1 - h / n / 4 / 2 := exp_neg_le_one_sub_half ht0 ht1
      _ = 1 - 2 * (h / n / 16) := by ring
  have hnt : (n : ℝ) * (h / n / 4) = h / 4 := by
    field_simp
  calc (2 : ℝ) ^ (-h) = Real.exp (Real.log 2 * (-h)) := Real.rpow_def_of_pos two_pos _
    _ ≤ Real.exp (n * (-(h / n / 4))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr quarter_le_log_two)]
    _ = Real.exp (-(h / n / 4)) ^ n := Real.exp_natCast_mul _ _
    _ ≤ (1 - 2 * (h / n / 16)) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hbase n

/-! ## Information sets -/

/-- Every subgroup of `Fin n → ZMod 2` has an information set: a set `I` of coordinates such
that projection to `I` is injective on `H` and `H` contains a vector restricting to each unit
vector of `I`. A smallest set with injective projection works. -/
theorem exists_infoSet {n : ℕ} (H : AddSubgroup (Fin n → ZMod 2)) :
    ∃ I : Finset (Fin n), (∀ u ∈ H, (∀ i ∈ I, u i = 0) → u = 0) ∧
      ∀ j ∈ I, ∃ u ∈ H, ∀ i ∈ I, u i = if i = j then 1 else 0 := by
  classical
  obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun I : Finset (Fin n) => ∀ u ∈ H, (∀ i ∈ I, u i = 0) → u = 0)
    Finset.card ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ hu =>
      funext fun i => hu i (Finset.mem_univ i)⟩⟩
  have hinj := (Finset.mem_filter.mp hI).2
  refine ⟨I, hinj, fun j hj => ?_⟩
  have hnot : ¬ ∀ u ∈ H, (∀ i ∈ I.erase j, u i = 0) → u = 0 := by
    intro hP
    have hle := hmin (I.erase j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
    rw [Finset.card_erase_of_mem hj] at hle
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨j, hj⟩
    omega
  push Not at hnot
  obtain ⟨u, hu, hzero, hne⟩ := hnot
  have huj : u j ≠ 0 := by
    intro h
    exact hne (hinj u hu fun i hi => by
      by_cases hij : i = j
      · rw [hij]
        exact h
      · exact hzero i (Finset.mem_erase.mpr ⟨hij, hi⟩))
  refine ⟨u, hu, fun i hi => ?_⟩
  split_ifs with hij
  · rw [hij]
    exact (zmod_two_eq_zero_or_one (u j)).resolve_left huj
  · exact hzero i (Finset.mem_erase.mpr ⟨hij, hi⟩)

/-- Projection to a set of coordinates is injective on `H` when only zero vanishes there. -/
theorem proj_injective {n : ℕ} {H : AddSubgroup (Fin n → ZMod 2)} {J : Finset (Fin n)}
    (hJ : ∀ u ∈ H, (∀ i ∈ J, u i = 0) → u = 0) :
    Function.Injective fun (v : H) (i : J) => v.1 i := by
  intro v w hvw
  have h := hJ (v.1 - w.1) (H.sub_mem v.2 w.2) fun i hi => by
    have hi' := congrFun hvw ⟨i, hi⟩
    simp only at hi'
    rw [Pi.sub_apply, hi', sub_self]
  exact Subtype.ext (sub_eq_zero.mp h)

/-- The binary functions on a finite set `J` number `2^|J|`. -/
theorem card_fun_finset {n : ℕ} (J : Finset (Fin n)) : Nat.card (J → ZMod 2) = 2 ^ J.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- If projection to `J` is injective on `H` then `|H| ≤ 2^|J|`. -/
theorem card_le_of_proj {n : ℕ} {H : AddSubgroup (Fin n → ZMod 2)} {J : Finset (Fin n)}
    (hJ : ∀ u ∈ H, (∀ i ∈ J, u i = 0) → u = 0) : Nat.card H ≤ 2 ^ J.card := by
  rw [← card_fun_finset J]
  exact Nat.card_le_card_of_injective _ (proj_injective hJ)

/-- An information set `I` of `H` has `|H| = 2^|I|`. -/
theorem card_eq_of_infoSet {n : ℕ} {H : AddSubgroup (Fin n → ZMod 2)} {I : Finset (Fin n)}
    (hinj : ∀ u ∈ H, (∀ i ∈ I, u i = 0) → u = 0)
    (hunit : ∀ j ∈ I, ∃ u ∈ H, ∀ i ∈ I, u i = if i = j then 1 else 0) :
    Nat.card H = 2 ^ I.card := by
  classical
  choose! u hu hu' using hunit
  have hsurj : Function.Surjective fun (v : H) (i : I) => v.1 i := by
    intro c
    refine ⟨⟨∑ j : I, (c j).val • u j, sum_mem fun j _ => nsmul_mem (hu j j.2) _⟩, ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · rw [hu' i i.2 i i.2, ite_eq_left rfl, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro j _ hji
      rw [hu' j j.2 i i.2, ite_eq_right fun h => hji (Subtype.ext h).symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨proj_injective hinj, hsurj⟩), card_fun_finset]

/-- An information set of `H` has size `log |H|`. -/
theorem logSize_of_infoSet {n : ℕ} {H : AddSubgroup (Fin n → ZMod 2)} {I : Finset (Fin n)}
    (hinj : ∀ u ∈ H, (∀ i ∈ I, u i = 0) → u = 0)
    (hunit : ∀ j ∈ I, ∃ u ∈ H, ∀ i ∈ I, u i = if i = j then 1 else 0) :
    logSize H = I.card := by
  rw [logSize, card_eq_of_infoSet hinj hunit]
  push_cast
  exact bits_two_pow _

/-! ## Constant rectangles have orthogonal directions -/

/-- The direction groups of a rectangle on which the dot product is constant are orthogonal. -/
theorem orthogonal_of_constant {n : ℕ} {H K : AddSubgroup (Fin n → ZMod 2)}
    {x y : Fin n → ZMod 2} (hc : ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y) :
    ∀ u ∈ H, ∀ v ∈ K, dot u v = 0 := by
  intro u hu v hv
  have h1 := hc (x + u) (y + v) (by simpa using hu) (by simpa using hv)
  have h2 := hc (x + u) y (by simpa using hu) (by simp)
  have h3 := hc x (y + v) (by simp) (by simpa using hv)
  rw [dot_add_left, dot_add_right, dot_add_right] at h1
  rw [dot_add_left] at h2
  rw [dot_add_right] at h3
  linear_combination h1 - h2 - h3

/-- If `K` is orthogonal to `H`, the coordinates outside an information set of `H` determine
the vectors of `K`. -/
theorem compl_infoSet_of_orthogonal {n : ℕ} {H K : AddSubgroup (Fin n → ZMod 2)}
    {I : Finset (Fin n)} (hunit : ∀ j ∈ I, ∃ u ∈ H, ∀ i ∈ I, u i = if i = j then 1 else 0)
    (horth : ∀ u ∈ H, ∀ v ∈ K, dot u v = 0) :
    ∀ v ∈ K, (∀ i ∈ Iᶜ, v i = 0) → v = 0 := by
  intro v hv hvz
  funext j
  show v j = 0
  by_cases hj : j ∈ I
  · obtain ⟨u, hu, hu'⟩ := hunit j hj
    have hdot : dot u v = v j := by
      unfold dot
      rw [Finset.sum_eq_single j]
      · rw [hu' j hj, ite_eq_left rfl, one_mul]
      · intro b _ hbj
        by_cases hb : b ∈ I
        · rw [hu' b hb, ite_eq_right hbj, zero_mul]
        · rw [hvz b (Finset.mem_compl.mpr hb), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hdot, horth u hu v hv]
  · exact hvz j (Finset.mem_compl.mpr hj)

/-- The two direction groups of a constant rectangle have log sizes summing to at most `n`, so
some side has codimension at least `n/2`. -/
theorem logSize_add_logSize_le_of_constant {n : ℕ} {H K : AddSubgroup (Fin n → ZMod 2)}
    {x y : Fin n → ZMod 2} (hc : ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y) :
    logSize H + logSize K ≤ n := by
  obtain ⟨I, hinj, hunit⟩ := exists_infoSet H
  have hK := card_le_of_proj (compl_infoSet_of_orthogonal hunit (orthogonal_of_constant hc))
  have hKpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hKle : logSize K ≤ Iᶜ.card := by
    rw [logSize, ← bits_two_pow Iᶜ.card]
    unfold bits
    exact div_le_div_of_nonneg_right (Real.log_le_log hKpos (by exact_mod_cast hK))
      (Real.log_pos one_lt_two).le
  have hcard : (I.card : ℝ) + Iᶜ.card = n := by
    exact_mod_cast (Finset.card_add_card_compl I).trans (Fintype.card_fin n)
  rw [logSize_of_infoSet hinj hunit]
  linarith

/-! ## Bernoulli mass of affine spaces -/

/-- If projection to `J` is injective on `H` and `θ ≤ 1/2`, every coset of `H` has Bernoulli
mass at most `(1 - θ)^|Jᶜ|`: given the coordinates in `J`, each other coordinate is fixed and
has mass at most `1 - θ`. -/
theorem cosetMass_le_of_proj {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (p : Law (Fin n → ZMod 2)) (hp : ∀ x, p.mass x = ∏ i, bitMass θ (x i))
    (H : AddSubgroup (Fin n → ZMod 2)) (J : Finset (Fin n))
    (hJ : ∀ u ∈ H, (∀ i ∈ J, u i = 0) → u = 0) (x : Fin n → ZMod 2) :
    cosetMass p H x ≤ (1 - θ) ^ Jᶜ.card := by
  classical
  have hθ1 : θ ≤ 1 := by linarith
  set g : Fin n → ZMod 2 → ℝ := fun i c => if i ∈ J then bitMass θ c else if c = 0 then 1 else 0
    with hg
  set τ : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun z i => if i ∈ J then z i else 0 with hτ
  have hg0 : ∀ i c, 0 ≤ g i c := fun i c => by
    simp only [hg]
    split_ifs
    · exact bitMass_nonneg hθ0 hθ1 c
    · exact zero_le_one
    · exact le_refl 0
  have hpoint : ∀ z, p.mass z ≤ (1 - θ) ^ Jᶜ.card * ∏ i, g i (τ z i) := by
    intro z
    have hgτ : ∏ i, g i (τ z i) = ∏ i ∈ J, bitMass θ (z i) := by
      rw [← Finset.prod_mul_prod_compl J]
      have hc : ∏ i ∈ Jᶜ, g i (τ z i) = 1 := Finset.prod_eq_one fun i hi => by
        simp [hg, hτ, Finset.mem_compl.mp hi]
      rw [hc, mul_one]
      exact Finset.prod_congr rfl fun i hi => by simp [hg, hτ, hi]
    rw [hp, hgτ, ← Finset.prod_mul_prod_compl J, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => bitMass_nonneg hθ0 hθ1 _)
    calc ∏ i ∈ Jᶜ, bitMass θ (z i) ≤ ∏ _i ∈ Jᶜ, (1 - θ) :=
          Finset.prod_le_prod₀ (fun i _ => bitMass_nonneg hθ0 hθ1 _) fun i _ => bitMass_le hθ _
      _ = (1 - θ) ^ Jᶜ.card := Finset.prod_const _
  have hsum : ∑ z, (if z - x ∈ H then ∏ i, g i (τ z i) else 0) ≤ 1 := by
    set S := Finset.univ.filter fun z => z - x ∈ H with hS
    have hinj : Set.InjOn τ S := by
      intro z hz z' hz' hzz
      have hz1 : z - x ∈ H := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      have hz2 : z' - x ∈ H := (Finset.mem_filter.mp (Finset.mem_coe.mp hz')).2
      have hmem : z - z' ∈ H := by
        have h := H.sub_mem hz1 hz2
        rwa [sub_sub_sub_cancel_right] at h
      have h0 := hJ (z - z') hmem fun i hi => by
        have hi' := congrFun hzz i
        simp only [hτ, hi, ↓reduceIte] at hi'
        rw [Pi.sub_apply, hi', sub_self]
      exact sub_eq_zero.mp h0
    have e1 : ∑ z, (if z - x ∈ H then ∏ i, g i (τ z i) else 0) =
        ∑ b ∈ S.image τ, ∏ i, g i (b i) := by
      rw [Finset.sum_image hinj, hS, Finset.sum_filter]
    have e2 : ∑ b ∈ S.image τ, ∏ i, g i (b i) ≤ ∑ b : Fin n → ZMod 2, ∏ i, g i (b i) :=
      Finset.sum_le_univ_sum_of_nonneg fun b => Finset.prod_nonneg fun i _ => hg0 i _
    have e3 : ∑ b : Fin n → ZMod 2, ∏ i, g i (b i) = 1 := by
      rw [← Fintype.prod_sum g]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ J
      · simp [hg, hi, sum_bitMass]
      · simp [hg, hi]
    linarith
  unfold cosetMass
  calc ∑ z, (if z - x ∈ H then p.mass z else 0)
      ≤ ∑ z, (if z - x ∈ H then (1 - θ) ^ Jᶜ.card * ∏ i, g i (τ z i) else 0) :=
        Finset.sum_le_sum fun z _ => by
          split_ifs
          · exact hpoint z
          · exact le_refl 0
    _ = (1 - θ) ^ Jᶜ.card * ∑ z, (if z - x ∈ H then ∏ i, g i (τ z i) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
    _ ≤ (1 - θ) ^ Jᶜ.card * 1 := mul_le_mul_of_nonneg_left hsum (pow_nonneg (by linarith) _)
    _ = (1 - θ) ^ Jᶜ.card := mul_one _

/-- A coset of a subgroup `H` of log size `d` has Bernoulli mass at most `(1 - θ)^(n - d)` for
`θ ≤ 1/2`. An affine space of codimension `r` has mass at most `(1 - θ)^r`. -/
theorem cosetMass_bernoulli_le {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (p : Law (Fin n → ZMod 2)) (hp : ∀ x, p.mass x = ∏ i, bitMass θ (x i))
    (H : AddSubgroup (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    cosetMass p H x ≤ (1 - θ) ^ ((n : ℝ) - logSize H) := by
  obtain ⟨I, hinj, hunit⟩ := exists_infoSet H
  have hmass := cosetMass_le_of_proj hθ0 hθ p hp H I hinj x
  have hle : I.card ≤ n := by simpa using Finset.card_le_univ I
  rw [Finset.card_compl, Fintype.card_fin] at hmass
  rw [logSize_of_infoSet hinj hunit, ← Nat.cast_sub hle, Real.rpow_natCast]
  exact hmass

/-- For independent Bernoulli laws with `θ ≤ 1/2`, the two masses of a rectangle on which the
dot product is constant have product at most `(1 - θ)^n`. -/
theorem cosetMass_mul_le_of_constant {n : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2)
    (p r : Law (Fin n → ZMod 2)) (hp : ∀ x, p.mass x = ∏ i, bitMass θ (x i))
    (hr : ∀ y, r.mass y = ∏ i, bitMass θ (y i)) {H K : AddSubgroup (Fin n → ZMod 2)}
    {x y : Fin n → ZMod 2} (hc : ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y) :
    cosetMass p H x * cosetMass r K y ≤ (1 - θ) ^ n := by
  obtain ⟨I, hinj, hunit⟩ := exists_infoSet H
  have hK := compl_infoSet_of_orthogonal hunit (orthogonal_of_constant hc)
  have h1 := cosetMass_le_of_proj hθ0 hθ p hp H I hinj x
  have h2 := cosetMass_le_of_proj hθ0 hθ r hr K Iᶜ hK y
  rw [compl_compl] at h2
  calc cosetMass p H x * cosetMass r K y ≤ (1 - θ) ^ Iᶜ.card * (1 - θ) ^ I.card :=
        mul_le_mul h1 h2 (cosetMass_nonneg r K y) (pow_nonneg (by linarith) _)
    _ = (1 - θ) ^ n := by
        rw [← pow_add, add_comm, Finset.card_add_card_compl, Fintype.card_fin]

/-! ## Sharpness -/

/-- The sharpness parameter `√(h/n)/4` lies in `[0, 1/4]` for `0 ≤ h ≤ n`. -/
theorem sharp_param_mem {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hhn : h ≤ n) :
    0 ≤ Real.sqrt (h / n) / 4 ∧ Real.sqrt (h / n) / 4 ≤ 1 / 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (h / n) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hnpos).mpr hhn)
  constructor
  · positivity
  · linarith

/-- Section 5. For `0 ≤ h ≤ n`, independent Bernoulli coordinates of parameter `√(h/n)/4` on
both sides have bias at least `2^(-h)`, and every constant rectangle loses at least `√(nh)/8`
bits on some side. -/
theorem binary_sharp {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (h0 : 0 ≤ h) (hhn : h ≤ n)
    (p r : Law (Fin n → ZMod 2))
    (hp : ∀ x, p.mass x = ∏ i, bitMass (Real.sqrt (h / n) / 4) (x i))
    (hr : ∀ y, r.mass y = ∏ i, bitMass (Real.sqrt (h / n) / 4) (y i)) :
    (2 : ℝ) ^ (-h) ≤ |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| ∧
      ∀ L : ℝ, rectangle p r dot L → Real.sqrt (n * h) / 8 ≤ L := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hθ0, hθ1⟩ := sharp_param_mem hn hhn
  set θ := Real.sqrt (h / n) / 4 with hθdef
  refine ⟨?_, fun L hL => ?_⟩
  · rw [bernoulli_bias p r hp hr]
    have hb := two_rpow_neg_le_sharp_bias hn h0 hhn
    exact hb.trans (le_abs_self _)
  · obtain ⟨H, K, x, y, hpm, hrm, hc⟩ := hL
    have hprod := cosetMass_mul_le_of_constant hθ0 (by linarith) p r hp hr hc
    have hexp : (1 - θ) ^ n ≤ Real.exp (n * (-θ)) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.one_sub_le_exp_neg θ]) n
    have h2 : (2 : ℝ) ^ (-L) * (2 : ℝ) ^ (-L) ≤ Real.exp (n * (-θ)) :=
      (mul_le_mul hpm hrm (Real.rpow_nonneg (by norm_num) _) (cosetMass_nonneg p H x)).trans
        (hprod.trans hexp)
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add, Real.exp_le_exp] at h2
    have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog1 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (two_pos : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hθn : θ * n = Real.sqrt (n * h) / 4 := by
      rw [hθdef, div_mul_eq_mul_div, sqrt_div_mul_self hnpos]
    have hθn0 : 0 ≤ θ * n := by positivity
    have hL0 : 0 ≤ L := by nlinarith
    nlinarith

/-- The square root in Theorem 1.1 is necessary: for `n ≥ 1` and `0 ≤ h ≤ n` there are
independent laws with bias at least `2^(-h)` for which every constant rectangle loses at least
`√(nh)/8` bits on some side. -/
theorem binary_sharp_exists {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (h0 : 0 ≤ h) (hhn : h ≤ n) :
    ∃ p r : Law (Fin n → ZMod 2),
      (2 : ℝ) ^ (-h) ≤ |∑ x, ∑ y, p.mass x * r.mass y * (if dot x y = 0 then 1 else -1)| ∧
      ∀ L : ℝ, rectangle p r dot L → Real.sqrt (n * h) / 8 ≤ L := by
  obtain ⟨hθ0, hθ1⟩ := sharp_param_mem hn hhn
  have hθ1' : Real.sqrt (h / n) / 4 ≤ 1 := by linarith
  exact ⟨_, _, binary_sharp hn h0 hhn (bernoulliLaw n _ hθ0 hθ1') (bernoulliLaw n _ hθ0 hθ1')
    (bernoulliLaw_mass n hθ0 hθ1') (bernoulliLaw_mass n hθ0 hθ1')⟩

/-! ## A low-weight layer -/

/-- The binary vector with support `s`. -/
def bitVector {n : ℕ} (s : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ s then 1 else 0

/-- Coordinates of the binary vector with support `s`. -/
theorem bitVector_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    bitVector s i = if i ∈ s then 1 else 0 := by
  simp only [bitVector]

/-- A binary vector determines its support. -/
theorem bitVector_injective {n : ℕ} : Function.Injective (bitVector (n := n)) := by
  intro s t hst
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  ext i
  have hi := congrFun hst i
  simp only [bitVector_apply] at hi
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

/-- The words of weight `r` in `Fin n → ZMod 2`. -/
def layer (n r : ℕ) : Finset (Fin n → ZMod 2) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).image bitVector

/-- The layer consists of the vectors with exactly `r` nonzero coordinates. -/
theorem mem_layer {n r : ℕ} (x : Fin n → ZMod 2) :
    x ∈ layer n r ↔ (Finset.univ.filter fun i => x i ≠ 0).card = r := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  constructor
  · intro hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_powersetCard] at hs
    rw [← hs.2]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [bitVector_apply, hi, h1]
  · intro hx
    refine Finset.mem_image.mpr
      ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩, funext fun i => ?_⟩
    rw [bitVector_apply]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ((zmod_two_eq_zero_or_one (x i)).resolve_left h).symm
    · exact (not_not.mp h).symm

/-- The layer of weight `r` has `C(n, r)` words. -/
theorem card_layer (n r : ℕ) : (layer n r).card = n.choose r := by
  rw [layer, Finset.card_image_of_injective _ bitVector_injective, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

open Classical in
/-- If projection to `J` is injective on `G`, a coset of `G` contains at most
`∑_{j ≤ r} C(|J|, j)` words of weight `r`, by projection onto the coordinates in `J`. -/
theorem card_layer_coset_le {n r : ℕ} {G : AddSubgroup (Fin n → ZMod 2)} {J : Finset (Fin n)}
    (hJ : ∀ u ∈ G, (∀ i ∈ J, u i = 0) → u = 0) (a : Fin n → ZMod 2) :
    ((layer n r).filter fun z => z - a ∈ G).card ≤
      ∑ j ∈ Finset.range (r + 1), J.card.choose j := by
  set Q := ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun s => bitVector s - a ∈ G
    with hQ
  have hcard : ((layer n r).filter fun z => z - a ∈ G).card = Q.card := by
    rw [layer, Finset.filter_image, Finset.card_image_of_injective _ bitVector_injective]
  have hinj : Set.InjOn (fun s => s ∩ J) Q := by
    intro s hs t ht hst
    simp only at hst
    have hs' := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have ht' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    apply bitVector_injective
    have hmem : bitVector s - bitVector t ∈ G := by
      have h := G.sub_mem hs' ht'
      rwa [sub_sub_sub_cancel_right] at h
    have h0 := hJ _ hmem fun i hi => by
      have hi' : i ∈ s ↔ i ∈ t := by
        constructor <;> intro h
        · have hmem : i ∈ s ∩ J := Finset.mem_inter.mpr ⟨h, hi⟩
          rw [hst] at hmem
          exact (Finset.mem_inter.mp hmem).1
        · have hmem : i ∈ t ∩ J := Finset.mem_inter.mpr ⟨h, hi⟩
          rw [← hst] at hmem
          exact (Finset.mem_inter.mp hmem).1
      simp only [Pi.sub_apply, bitVector_apply, hi', sub_self]
    exact sub_eq_zero.mp h0
  have hsub : Q.image (fun s => s ∩ J) ⊆
      (Finset.range (r + 1)).biUnion fun j => J.powersetCard j := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    have hsr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    have hle := Finset.card_le_card (Finset.inter_subset_left : s ∩ J ⊆ s)
    exact Finset.mem_biUnion.mpr ⟨(s ∩ J).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩⟩
  rw [hcard, ← Finset.card_image_of_injOn hinj]
  calc (Q.image fun s => s ∩ J).card
      ≤ ((Finset.range (r + 1)).biUnion fun j => J.powersetCard j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (r + 1), (J.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), J.card.choose j := by
        simp only [Finset.card_powersetCard]

/-- Halving the ground set divides the binomial coefficient by at least `2^r`:
`2^r C(M, r) ≤ C(n, r)` when `2M ≤ n`. -/
theorem two_pow_mul_choose_le {M n : ℕ} (h : 2 * M ≤ n) (r : ℕ) :
    2 ^ r * M.choose r ≤ n.choose r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hM := Nat.choose_succ_right_eq M k
    have hn := Nat.choose_succ_right_eq n k
    have hk : 2 * (M - k) ≤ n - k := by omega
    have key : 2 ^ (k + 1) * M.choose (k + 1) * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
      calc 2 ^ (k + 1) * M.choose (k + 1) * (k + 1)
          = 2 ^ k * M.choose k * (2 * (M - k)) := by
            rw [mul_assoc, hM, pow_succ]
            ring
        _ ≤ n.choose k * (n - k) := Nat.mul_le_mul ih hk
        _ = n.choose (k + 1) * (k + 1) := hn.symm
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos k)

/-- When `3r ≤ M + 1` each binomial coefficient before index `r` is at most half its
successor, so `∑_{j ≤ r} C(M, j) ≤ 2 C(M, r)`. -/
theorem sum_choose_le_two_mul {M : ℕ} (r : ℕ) (h : 3 * r ≤ M + 1) :
    ∑ j ∈ Finset.range (r + 1), M.choose j ≤ 2 * M.choose r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk := Nat.choose_succ_right_eq M k
    have hdouble : 2 * M.choose k ≤ M.choose (k + 1) := by
      have key : 2 * M.choose k * (k + 1) ≤ M.choose (k + 1) * (k + 1) := by
        rw [hk]
        calc 2 * M.choose k * (k + 1) = M.choose k * (2 * (k + 1)) := by ring
          _ ≤ M.choose k * (M - k) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos k)
    have := ih (by omega)
    omega

open Classical in
/-- For the layer of weight `r` with `9r² ≤ n`, every rectangle with constant inner product
keeps at most a `2^(1-r)` fraction of the layer on one side. -/
theorem layer_rectangle {n r : ℕ} (hr : 9 * r ^ 2 ≤ n) {H K : AddSubgroup (Fin n → ZMod 2)}
    {x y : Fin n → ZMod 2} (hc : ∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y) :
    2 ^ r * ((layer n r).filter fun z => z - x ∈ H).card ≤ 2 * (layer n r).card ∨
      2 ^ r * ((layer n r).filter fun w => w - y ∈ K).card ≤ 2 * (layer n r).card := by
  obtain ⟨I, hinj, hunit⟩ := exists_infoSet H
  have hK := compl_infoSet_of_orthogonal hunit (orthogonal_of_constant hc)
  have h3r : 3 * r ≤ n / 2 + 1 := by
    rcases Nat.lt_or_ge (3 * r) 2 with hlt | hge
    · omega
    · have h6 : 2 * (3 * r) ≤ n := by nlinarith
      omega
  have hM : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have bound : ∀ J : Finset (Fin n), J.card ≤ n / 2 →
      2 ^ r * ∑ j ∈ Finset.range (r + 1), J.card.choose j ≤ 2 * n.choose r := by
    intro J hJ
    calc 2 ^ r * ∑ j ∈ Finset.range (r + 1), J.card.choose j
        ≤ 2 ^ r * ∑ j ∈ Finset.range (r + 1), (n / 2).choose j :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hJ)
      _ ≤ 2 ^ r * (2 * (n / 2).choose r) := Nat.mul_le_mul_left _ (sum_choose_le_two_mul r h3r)
      _ = 2 * (2 ^ r * (n / 2).choose r) := by ring
      _ ≤ 2 * n.choose r := Nat.mul_le_mul_left _ (two_pow_mul_choose_le hM r)
  have hcards : I.card + Iᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  rw [card_layer]
  by_cases hI : I.card ≤ n / 2
  · exact Or.inl ((Nat.mul_le_mul_left _ (card_layer_coset_le hinj x)).trans (bound I hI))
  · exact Or.inr ((Nat.mul_le_mul_left _ (card_layer_coset_le hK y)).trans
      (bound Iᶜ (by omega)))

/-- Disjoint supports have inner product zero. -/
theorem dot_bitVector_of_disjoint {n : ℕ} {s t : Finset (Fin n)} (h : s ∩ t = ∅) :
    dot (bitVector s) (bitVector t) = 0 := by
  unfold dot
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [bitVector_apply]
  by_cases hs : i ∈ s
  · have ht : i ∉ t := fun ht => by
      have hmem : i ∈ s ∩ t := Finset.mem_inter.mpr ⟨hs, ht⟩
      rw [h] at hmem
      exact Finset.notMem_empty i hmem
    simp [hs, ht]
  · simp [hs]

/-- The sign of the inner product of two words is at least `1 - 2|s ∩ t|`. -/
theorem one_sub_two_card_inter_le {n : ℕ} (s t : Finset (Fin n)) :
    1 - 2 * ((s ∩ t).card : ℝ) ≤ if dot (bitVector s) (bitVector t) = 0 then 1 else -1 := by
  by_cases h : s ∩ t = ∅
  · rw [dot_bitVector_of_disjoint h, h]
    simp
  · have hpos : 1 ≤ (s ∩ t).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h)
    have hpos' : (1 : ℝ) ≤ (s ∩ t).card := by exact_mod_cast hpos
    split_ifs <;> linarith

/-- Each coordinate lies in the support of a fraction `r/n` of the words of weight `r`. -/
theorem card_filter_mem_powersetCard {n r : ℕ} (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard r).filter fun s => i ∈ s).card * n =
      r * n.choose r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hcompl : (((Finset.univ : Finset (Fin (m + 1))).powersetCard r).filter fun s => ¬ i ∈ s) =
      (Finset.univ.erase i).powersetCard r := by
    ext s
    simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1))).powersetCard r) (fun s => i ∈ s)
  rw [hcompl, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at hsplit
  cases r with
  | zero => simp at hsplit ⊢
  | succ k =>
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one] at hsplit
    have hc : (((Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1)).filter
        fun s => i ∈ s).card = m.choose k := by omega
    rw [hc, mul_comm, Nat.add_one_mul_choose_eq]
    ring

/-- Double counting: `∑_{s,t ∈ P} |s ∩ t| = ∑_i c_i²`, where `c_i` counts the sets of `P`
containing `i`. -/
theorem sum_card_inter {n : ℕ} (P : Finset (Finset (Fin n))) :
    ∑ s ∈ P, ∑ t ∈ P, ((s ∩ t).card : ℝ) = ∑ i, ((P.filter fun s => i ∈ s).card : ℝ) ^ 2 := by
  have h : ∀ s t : Finset (Fin n), ((s ∩ t).card : ℝ) =
      ∑ i, (if i ∈ s then (1 : ℝ) else 0) * (if i ∈ t then 1 else 0) := by
    intro s t
    have hfil : (Finset.univ.filter fun i => i ∈ s ∩ t) = s ∩ t := by
      ext i
      simp
    rw [← hfil, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]
  calc ∑ s ∈ P, ∑ t ∈ P, ((s ∩ t).card : ℝ)
      = ∑ s ∈ P, ∑ t ∈ P, ∑ i, (if i ∈ s then (1 : ℝ) else 0) * (if i ∈ t then 1 else 0) := by
        simp only [h]
    _ = ∑ s ∈ P, ∑ i, ∑ t ∈ P, (if i ∈ s then (1 : ℝ) else 0) * (if i ∈ t then 1 else 0) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ i, ∑ s ∈ P, ∑ t ∈ P, (if i ∈ s then (1 : ℝ) else 0) * (if i ∈ t then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ i, (∑ s ∈ P, if i ∈ s then (1 : ℝ) else 0) * (∑ t ∈ P, if i ∈ t then (1 : ℝ) else 0) :=
        by simp only [Finset.sum_mul_sum]
    _ = ∑ i, ((P.filter fun s => i ∈ s).card : ℝ) ^ 2 := by
        simp only [Finset.sum_boole, sq]

/-- For `9r² ≤ n` the layer of weight `r` has inner-product bias at least `7/9`: the mean
overlap of two words is `r²/n ≤ 1/9`. -/
theorem layer_bias {n r : ℕ} (hn : 1 ≤ n) (hr : 9 * r ^ 2 ≤ n) :
    (7 : ℝ) / 9 ≤ |∑ x ∈ layer n r, ∑ y ∈ layer n r, (if dot x y = 0 then (1 : ℝ) else -1)| /
      ((layer n r).card * (layer n r).card) := by
  set P := (Finset.univ : Finset (Fin n)).powersetCard r with hP
  have hrn : r ≤ n := by nlinarith
  have hNpos : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hrn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hPcard : (P.card : ℝ) = n.choose r := by
    rw [hP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ x ∈ layer n r, ∑ y ∈ layer n r, (if dot x y = 0 then (1 : ℝ) else -1) =
      ∑ s ∈ P, ∑ t ∈ P, (if dot (bitVector s) (bitVector t) = 0 then (1 : ℝ) else -1) := by
    rw [layer, Finset.sum_image fun s _ t _ h => bitVector_injective h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_image fun s _ t _ h => bitVector_injective h]
  have hlow : (n.choose r : ℝ) * n.choose r - 2 * ∑ s ∈ P, ∑ t ∈ P, ((s ∩ t).card : ℝ) ≤
      ∑ s ∈ P, ∑ t ∈ P, (if dot (bitVector s) (bitVector t) = 0 then (1 : ℝ) else -1) := by
    have hle := Finset.sum_le_sum fun s (_ : s ∈ P) =>
      Finset.sum_le_sum fun t (_ : t ∈ P) => one_sub_two_card_inter_le s t
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      mul_one, hPcard] at hle
    linarith
  have hover : ∑ s ∈ P, ∑ t ∈ P, ((s ∩ t).card : ℝ) ≤ n.choose r * n.choose r / 9 := by
    rw [sum_card_inter]
    have hc : ∀ i : Fin n, ((P.filter fun s => i ∈ s).card : ℝ) = r * n.choose r / n := by
      intro i
      rw [eq_div_iff hnpos.ne']
      exact_mod_cast card_filter_mem_powersetCard i
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr' : (9 : ℝ) * r ^ 2 ≤ n := by exact_mod_cast hr
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hN2 : (0 : ℝ) ≤ (n.choose r : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hr' hN2]
  rw [card_layer, hsum, le_div_iff₀ (by positivity)]
  calc 7 / 9 * ((n.choose r : ℝ) * n.choose r)
      ≤ (n.choose r : ℝ) * n.choose r - 2 * ∑ s ∈ P, ∑ t ∈ P, ((s ∩ t).card : ℝ) := by
        linarith
    _ ≤ _ := hlow
    _ ≤ _ := le_abs_self _

/-- The printed weight `⌊√n/3⌋` satisfies `9 ⌊√n/3⌋² ≤ n`. -/
theorem nine_mul_floor_sq_le (n : ℕ) : 9 * ⌊Real.sqrt n / 3⌋₊ ^ 2 ≤ n := by
  have h0 : 0 ≤ Real.sqrt n / 3 := by positivity
  have h1 : (⌊Real.sqrt n / 3⌋₊ : ℝ) ≤ Real.sqrt n / 3 := Nat.floor_le h0
  have hs := Real.sq_sqrt (Nat.cast_nonneg n)
  have hr0 : (0 : ℝ) ≤ ⌊Real.sqrt n / 3⌋₊ := Nat.cast_nonneg _
  have h2 : ((9 * ⌊Real.sqrt n / 3⌋₊ ^ 2 : ℕ) : ℝ) ≤ n := by
    push_cast
    nlinarith [mul_le_mul h1 h1 hr0 h0]
  exact_mod_cast h2

/-- `2^r a ≤ 2b` with `b > 0` says that `a / b ≤ 2^(1-r)`. -/
theorem div_le_two_rpow_one_sub {a b r : ℕ} (hb : 0 < b) (h : 2 ^ r * a ≤ 2 * b) :
    (a : ℝ) / b ≤ (2 : ℝ) ^ (1 - (r : ℝ)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast,
    div_le_div_iff₀ hb' (by positivity)]
  have h' : ((2 ^ r * a : ℕ) : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

open Classical in
/-- Section 5, the layer example. The words of weight `r = ⌊√n/3⌋` have inner-product bias at
least `7/9`, yet every rectangle with constant inner product keeps at most a `2^(1-r)` fraction
of the layer on one side. -/
theorem layer_sharp {n : ℕ} (hn : 1 ≤ n) :
    (7 : ℝ) / 9 ≤ |∑ x ∈ layer n ⌊Real.sqrt n / 3⌋₊, ∑ y ∈ layer n ⌊Real.sqrt n / 3⌋₊,
        (if dot x y = 0 then (1 : ℝ) else -1)| /
        ((layer n ⌊Real.sqrt n / 3⌋₊).card * (layer n ⌊Real.sqrt n / 3⌋₊).card) ∧
      ∀ (H K : AddSubgroup (Fin n → ZMod 2)) (x y : Fin n → ZMod 2),
        (∀ z w, z - x ∈ H → w - y ∈ K → dot z w = dot x y) →
        (((layer n ⌊Real.sqrt n / 3⌋₊).filter fun z => z - x ∈ H).card : ℝ) /
            (layer n ⌊Real.sqrt n / 3⌋₊).card ≤ (2 : ℝ) ^ (1 - (⌊Real.sqrt n / 3⌋₊ : ℝ)) ∨
          (((layer n ⌊Real.sqrt n / 3⌋₊).filter fun w => w - y ∈ K).card : ℝ) /
            (layer n ⌊Real.sqrt n / 3⌋₊).card ≤ (2 : ℝ) ^ (1 - (⌊Real.sqrt n / 3⌋₊ : ℝ)) := by
  have hr := nine_mul_floor_sq_le n
  refine ⟨layer_bias hn hr, fun H K x y hc => ?_⟩
  have hpos : 0 < (layer n ⌊Real.sqrt n / 3⌋₊).card := by
    rw [card_layer]
    exact Nat.choose_pos (by nlinarith)
  rcases layer_rectangle hr hc with h | h
  · exact Or.inl (div_le_two_rpow_one_sub hpos h)
  · exact Or.inr (div_le_two_rpow_one_sub hpos h)

end ApproximateDuality
