module

public import PSUpper

/-! Counting residual polynomials for the coordinate program upper bound. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem split_mon {p t : ℕ} (s : Finset (Fin (p + t))) :
    ∃ (A : Finset (Fin p)) (B : Finset (Fin t)), A.card + B.card = s.card ∧
      ∀ (x : V p) (y : V t), mon (Fin.append x y) s = mon x A * mon y B := by
  let e : Fin p ⊕ Fin t ≃ Fin (p + t) := finSumFinEquiv
  let u := s.map e.symm.toEmbedding
  refine ⟨u.toLeft, u.toRight, ?_, ?_⟩
  · rw [Finset.card_toLeft_add_card_toRight, Finset.card_map]
  intro x y
  calc
    mon (Fin.append x y) s = ∏ i ∈ u, Fin.append x y (e i) := by simp [u, mon]
    _ = mon x u.toLeft * mon y u.toRight := by
      rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
        Fin.append_right, mon]

private theorem mon_difference {p t d : ℕ} (s : Term (p + t) (d + 1)) (a : F) (x : V p) :
    ∃ g : Coeff t d, ∀ y : V t, eval g y =
      a * mon (Fin.append x y) s.val - a * mon (Fin.append (0 : V p) y) s.val := by
  obtain ⟨A, B, hcard, hmon⟩ := split_mon s.val
  by_cases h : B.card ≤ d
  · let z : Term t d := ⟨B, h⟩
    refine ⟨fun i => if z = i then a * mon x A - a * mon 0 A else 0, ?_⟩
    intro y
    rw [hmon, hmon]
    simp [eval, ite_mul, z, sub_mul, mul_assoc]
  · have hsize := s.property
    have hempty : A = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨0, fun y => ?_⟩
    rw [hmon, hmon, hempty]
    simp [eval, mon]

/-- Subtracting the residual at the zero prefix cancels every suffix term of degree
`d + 1`. -/
private theorem residual_difference {p t d : ℕ} (f : Coeff (p + t) (d + 1)) (x : V p) :
    ∃ g : Coeff t d, ∀ y : V t, eval g y =
      suffixResidual p t (eval f) x y - suffixResidual p t (eval f) 0 y := by
  choose g hg using fun s => mon_difference s (f s) x
  refine ⟨fun i => ∑ s, g s i, fun y => ?_⟩
  simp only [suffixResidual, eval, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => hg s y

/-- Pad a monomial with extra coordinates to obtain a set of size exactly `d`. -/
private theorem term_count (t d : ℕ) : Fintype.card (Term t d) ≤ (t + d).choose d := by
  have hfill (s : Term t d) : ∃ u : Finset (Fin d), u.card = d - s.val.card := by
    obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin d))) (n := d - s.val.card) (by simp)
    exact ⟨u, hu⟩
  choose fill hfill using hfill
  let pad : Term t d → {u : Finset (Fin t ⊕ Fin d) // u.card = d} := fun s =>
    ⟨s.val.disjSum (fill s), by rw [Finset.card_disjSum, hfill, Nat.add_sub_of_le s.property]⟩
  have hinj : Function.Injective pad := by
    intro s s' h
    exact Subtype.ext (Finset.disjSum_inj.mp (congrArg Subtype.val h)).1
  simpa only [Fintype.card_finset_len, Fintype.card_sum, Fintype.card_fin] using
    Fintype.card_le_of_injective pad hinj

private theorem residual_count {p t d : ℕ} (f : Coeff (p + t) (d + 1)) :
    Nat.card (Set.range (suffixResidual p t (eval f))) ≤ 2 ^ (t + d).choose d := by
  let translate : Coeff t d → V t → F := fun g y =>
    eval g y + suffixResidual p t (eval f) 0 y
  have hsub : Set.range (suffixResidual p t (eval f)) ⊆ Set.range translate := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := residual_difference f x
    exact ⟨g, funext fun y => eq_sub_iff_add_eq.mp (hg y)⟩
  calc
    _ ≤ Nat.card (Set.range translate) := Nat.card_mono (Set.finite_range _) hsub
    _ ≤ Nat.card (Coeff t d) := Finite.card_range_le _
    _ = 2 ^ Fintype.card (Term t d) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    _ ≤ 2 ^ (t + d).choose d := Nat.pow_le_pow_right (by decide) (term_count t d)

private theorem choose_gap (t d : ℕ) (hd : 2 ≤ d) :
    (t + d).choose d + 2 * t ≤ (t + d + 2).choose d := by
  have hstep : t ≤ (t + d).choose (d - 1) := by
    calc
      t ≤ t + 2 := Nat.le_add_right _ _
      _ = (t + 2).choose 1 := (Nat.choose_one_right _).symm
      _ = (t + 2).choose (t + 1) := Nat.choose_symm_of_eq_add (by omega)
      _ ≤ (t + d).choose (t + 1) := Nat.choose_le_choose _ (by omega)
      _ = (t + d).choose (d - 1) := Nat.choose_symm_of_eq_add (by omega)
  have hnext : t ≤ (t + d + 1).choose (d - 1) := hstep.trans (Nat.choose_le_succ _ _)
  rw [Nat.choose_succ_left (t + d + 1) d (by omega),
      Nat.choose_succ_left (t + d) d (by omega)]
  omega

private theorem suffix_budget {n d G : ℕ} (hd : 2 ≤ d) (hG : G ^ d ≤ d.factorial * n)
    (t : ℕ) (ht : t + d + 4 = G) : (t + d).choose d + 2 * t ≤ n := by
  calc
    (t + d).choose d + 2 * t ≤ (t + d + 2).choose d := choose_gap t d hd
    _ ≤ G.choose d := Nat.choose_le_choose _ (by omega)
    _ ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos d)
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.descFactorial_le_pow G d).trans hG

/-- Sharing one tree per residual gives a coordinate program with
`s * 2 ^ G ≤ 2 ^ (n + d + 5)` for all `n ≥ (d + 4) ^ d`. -/
theorem coordinate_upper_of_residuals (hu : CoordinateProgramOfResiduals) :
    CoordinateProgramUpper := by
  intro d hd
  refine ⟨(d + 4) ^ d, ?_⟩
  intro n hn G hG hG'
  have hlarge : d + 4 ≤ G := by
    by_contra! h
    apply not_le_of_gt hG'
    calc
      (G + 1) ^ d ≤ (d + 4) ^ d := Nat.pow_le_pow_left h _
      _ ≤ n := hn
      _ ≤ d.factorial * n := Nat.le_mul_of_pos_left n (Nat.factorial_pos d)
  let t := G - d - 4
  have ht : t + d + 4 = G := by omega
  have hbudget := suffix_budget hd hG t ht
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show t ≤ n by omega)
  intro f
  obtain ⟨s, P, hcoord, hrun, hs⟩ :=
    hu p t ((t + d).choose d) (eval f) (residual_count f)
  refine ⟨s, P, hcoord, hrun, ?_⟩
  have htrees : 2 ^ ((t + d).choose d + t) ≤ 2 ^ p :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : s ≤ 2 ^ (p + 1) := by
    rw [pow_succ, mul_two]
    exact hs.trans (Nat.add_le_add le_rfl htrees)
  have exponents : p + 1 + G = p + t + d + 5 := by omega
  simpa only [← pow_add, exponents] using Nat.mul_le_mul_right (2 ^ G) hsize

end PolynomialSums
