module

public import PEConeFinishTranslation
public import PESlopeGridMaps

public section
noncomputable section

/-! # Pivots for varying orders on a finite grid -/

section

open Classical

namespace PolylogExtractors.Grid

variable {K I : Type*} [Field K] [Fintype I]

/-- A fixed enumeration of the coordinates resolves ties independently of the subspace. -/
@[expose] def pivotKey (score : I → ℤ) (i : I) : ℤ ×ₗ Fin (Fintype.card I) :=
  toLex (score i, Fintype.equivFin I i)

private theorem pivotKey_injective (score : I → ℤ) : Function.Injective (pivotKey score) := by
  intro i j h
  exact (Fintype.equivFin I).injective (congrArg Prod.snd (toLex.injective h))

/-- All last nonzero coordinates of vectors in the subspace. -/
@[expose] def pivots (W : Submodule K (I → K)) (score : I → ℤ) : Finset I :=
  Finset.univ.filter fun i => ∃ w ∈ W, w i ≠ 0 ∧
    ∀ j, w j ≠ 0 → pivotKey score j ≤ pivotKey score i

variable {W W' : Submodule K (I → K)} {s s' : I → ℤ}

theorem mem_pivots {i : I} : i ∈ pivots W s ↔
    ∃ w ∈ W, w i ≠ 0 ∧ ∀ j, w j ≠ 0 → pivotKey s j ≤ pivotKey s i := by
  simp only [pivots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem pivots_mono (h : W ≤ W') (s : I → ℤ) : pivots W s ⊆ pivots W' s := by
  intro i hi
  obtain ⟨w, hw, hlast⟩ := mem_pivots.mp hi
  exact mem_pivots.mpr ⟨w, h hw, hlast⟩

private theorem bot_of_pivots_empty (h : pivots W s = ∅) : W = ⊥ := by
  apply W.eq_bot_iff.mpr
  intro w hw
  funext i
  change w i = 0
  by_contra hi
  let T := Finset.univ.filter fun j => w j ≠ 0
  obtain ⟨x, hx, hmax⟩ := T.exists_max_image (pivotKey s)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hp : x ∈ pivots W s := mem_pivots.mpr
    ⟨w, hw, (Finset.mem_filter.mp hx).2,
      fun j hj => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  rw [h] at hp
  exact Finset.notMem_empty _ hp

/-- Killing the largest pivot removes exactly that coordinate and costs one dimension. -/
theorem card_pivots (W : Submodule K (I → K)) (s : I → ℤ) :
    (pivots W s).card = Module.finrank K W := by
  generalize hp : pivots W s = P
  induction P using Finset.induction_on_max_value (pivotKey s) generalizing W with
  | empty => rw [bot_of_pivots_empty hp, finrank_bot, Finset.card_empty]
  | insert i P hi hmax ih =>
    let f : W →ₗ[K] K := (LinearMap.proj i : (I → K) →ₗ[K] K).comp W.subtype
    let V := (LinearMap.ker f).map W.subtype
    have hf : f ≠ 0 := by
      have h : i ∈ pivots W s := hp.symm ▸ Finset.mem_insert_self _ _
      obtain ⟨w, hw, hwi, _⟩ := mem_pivots.mp h
      intro hzero
      exact hwi (DFunLike.congr_fun hzero ⟨w, hw⟩)
    have hV : pivots V s = P := by
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, hvx, hlast⟩ := mem_pivots.mp hx
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
        have h : x ∈ pivots W s := mem_pivots.mpr ⟨w, w.property, hvx, hlast⟩
        rw [hp, Finset.mem_insert] at h
        exact h.resolve_left (by rintro rfl; exact hvx hw)
      · intro hx
        have h : x ∈ pivots W s := hp.symm ▸ Finset.mem_insert_of_mem hx
        obtain ⟨w, hw, hwx, hlast⟩ := mem_pivots.mp h
        have hwi : w i = 0 := by
          by_contra hn
          have eq := pivotKey_injective s (le_antisymm (hmax x hx) (hlast i hn))
          exact hi (eq ▸ hx)
        exact mem_pivots.mpr ⟨w, Submodule.mem_map.mpr ⟨⟨w, hw⟩, hwi, rfl⟩, hwx, hlast⟩
    rw [Finset.card_insert_of_notMem hi, ih V hV, Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hf

/-- On each part the permutation shifts all scores by a common constant.
    It suffices to exclude ties for the source order. -/
theorem image_pivots_subset [DecidableEq I] {J : Type*} [DecidableEq J]
    (e : Equiv.Perm I) (color : I → J) (hs : Function.Injective s')
    (hshift : ∀ x y, color x = color y → s (e x) - s' x = s (e y) - s' y)
    (hpart : ∀ j, ∀ w ∈ W, (fun i => if color (e.symm i) = j then w (e.symm i) else 0) ∈ W') :
    (pivots W s').image e ⊆ pivots W' s := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨w, hw, hwx, hlast⟩ := mem_pivots.mp hx
  refine mem_pivots.mpr ⟨_, hpart (color x) w hw, ?_, ?_⟩
  · simpa only [e.symm_apply_apply, ite_true] using hwx
  intro j hj
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [e.symm_apply_apply] at hj
  by_cases h : color y = color x
  · rw [ite_eq_left h] at hj
    rcases Prod.Lex.toLex_le_toLex.mp (hlast y hj) with hlt | ⟨heq, _⟩
    · apply Prod.Lex.toLex_le_toLex.mpr
      left
      change s' y < s' x at hlt
      change s (e y) < s (e x)
      have := hshift y x h
      omega
    · exact le_of_eq (congrArg (fun z => pivotKey s (e z)) (hs heq))
  exact (hj (ite_eq_right h)).elim

section Comparison

variable [DecidableEq I] {A B H : Finset I} {r d : ℕ}

omit [Fintype I] in
/-- Two equal-sized subsets of a common set differ by at most twice its excess. -/
theorem card_symmDiff_le_of_subset (hA : A.card = r) (hB : B.card = r)
    (hAH : A ⊆ H) (hBH : B ⊆ H) (hH : H.card ≤ r + d) :
    (symmDiff A B).card ≤ 2 * d := by
  rw [Finset.symmDiff_def]
  apply (Finset.card_union_le _ _).trans
  have hAB := Finset.card_le_card (Finset.union_subset hAH hBH)
  have hBA := Finset.card_le_card (Finset.union_subset hBH hAH)
  have a := Finset.card_sdiff_add_card A B
  have b := Finset.card_sdiff_add_card B A
  omega

/-- The ambient bound works even when the scores have ties. -/
theorem card_symmDiff_le_min (hA : A.card = r) (hB : B.card = r) :
    (symmDiff A B).card ≤ 2 * min r (Fintype.card I - r) := by
  apply card_symmDiff_le_of_subset hA hB Finset.subset_union_left Finset.subset_union_right
  have a := Finset.card_union_le A B
  have b := Finset.card_le_univ (A ∪ B)
  omega

end Comparison

end PolylogExtractors.Grid

end

/-! ## Total variation of pivot sets under a permutation of the orders -/

section

open Classical Finset

namespace PolylogExtractors.Grid

variable {K I : Type*} [Field K] [Fintype I] {W W' : Submodule K (I → K)}

/-- For each parameter, compare the pivots with the transported pivots of the source order.
    The extra error depends only on the number of source orders with ties. -/
theorem sum_card_symmDiff_pivots_le [DecidableEq I] {T J : Type*} [Fintype T] [DecidableEq J]
    (score : T → I → ℤ) (f : T → Equiv.Perm I) (ρ : Equiv.Perm T) (color : T → I → J)
    {r d B : ℕ} (hr : Module.finrank K W = r) (hW : W ≤ W')
    (hd : Module.finrank K W' ≤ r + d)
    (hbad : (univ.filter fun t => ¬ Function.Injective (score t)).card ≤ B)
    (hshift : ∀ t x y, color t x = color t y →
      score t (f t x) - score (ρ t) x = score t (f t y) - score (ρ t) y)
    (hpart : ∀ t j, ∀ w ∈ W,
      (fun i => if color t ((f t).symm i) = j then w ((f t).symm i) else 0) ∈ W') :
    (∑ t, (symmDiff (pivots W (score t)) ((pivots W (score (ρ t))).image (f t))).card) ≤
      Fintype.card T * (2 * d) + B * (2 * min r (Fintype.card I - r)) := by
  let C := 2 * min r (Fintype.card I - r)
  calc
    _ ≤ ∑ t, (2 * d + if ¬ Function.Injective (score (ρ t)) then C else 0) := by
      apply sum_le_sum
      intro t _
      have hA := (card_pivots W (score t)).trans hr
      have hB : ((pivots W (score (ρ t))).image (f t)).card = r := by
        rw [card_image_of_injective _ (f t).injective, card_pivots, hr]
      by_cases ht : Function.Injective (score (ρ t))
      · rw [ite_eq_right (not_not.mpr ht), add_zero]
        refine card_symmDiff_le_of_subset hA hB (pivots_mono hW (score t)) ?_ ?_
        · exact image_pivots_subset (f t) (color t) ht (hshift t) (hpart t)
        · rw [card_pivots]
          exact hd
      · rw [ite_eq_left ht]
        exact (card_symmDiff_le_min hA hB).trans (Nat.le_add_left _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        Equiv.sum_comp ρ (fun t => if ¬ Function.Injective (score t) then C else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right C hbad) _

end PolylogExtractors.Grid

end

/-! ## Fourier mass of finite sets and their differences -/

section

namespace PolylogExtractors.Grid

variable {a : ℕ} [NeZero a]

private def indicator (A : Finset (Cube a)) (x : Cube a) : ℂ :=
  if x ∈ A then 1 else 0

private theorem sum_indicator_mul (A : Finset (Cube a)) (v : Cube a) :
    ∑ x, indicator A x * character (dot x v) = ∑ x ∈ A, character (dot x v) := by
  simp only [indicator, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem_eq]

private theorem sum_character_zero (A : Finset (Cube a)) :
    ∑ x ∈ A, character (dot x 0) = (A.card : ℂ) := by
  simp [dot, character]

private theorem sum_support (A : Finset (Cube a)) (f : Cube a → ℝ)
    (hf : ∀ x, f x = if x ∈ A then 1 else 0) : ∑ x, f x = (A.card : ℝ) := by
  simp_rw [hf]
  rw [Finset.sum_ite_mem_eq]
  simp

/-- The squared norm loses exactly the square of the size at frequency zero. -/
theorem sum_norm_spec_sq (A : Finset (Cube a)) :
    ∑ v, ‖spec A v‖ ^ 2 =
      (A.card : ℝ) * ((Fintype.card (Cube a) : ℝ) - (A.card : ℝ)) := by
  have hs : ∑ x, ‖indicator A x‖ ^ 2 = (A.card : ℝ) := by
    apply sum_support A
    intro x
    by_cases h : x ∈ A <;> simp [indicator, h]
  calc
    _ = ∑ v : Cube a, (‖∑ x, indicator A x * character (dot x v)‖ ^ 2 -
          if v = 0 then (A.card : ℝ) ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sum_indicator_mul]
      by_cases h : v = 0
      · subst v
        rw [sum_character_zero, Complex.norm_natCast]
        simp
      · simp [spec, h]
    _ = _ := by
      rw [Finset.sum_sub_distrib, cube_parseval, hs, Fintype.sum_ite_eq']
      ring

/-- For sets of equal size the constant terms cancel before applying Parseval. -/
theorem sum_norm_spec_sub_sq (A B : Finset (Cube a)) (h : A.card = B.card) :
    ∑ v, ‖spec A v - spec B v‖ ^ 2 =
      (Fintype.card (Cube a) : ℝ) * ((symmDiff A B).card : ℝ) := by
  have hs (v : Cube a) : spec A v - spec B v =
      ∑ x, (indicator A x - indicator B x) * character (dot x v) := by
    simp only [sub_mul, Finset.sum_sub_distrib, sum_indicator_mul]
    by_cases hv : v = 0
    · subst v
      rw [spec_zero, spec_zero, sum_character_zero, sum_character_zero, h]
      simp
    · simp [spec, hv]
  simp_rw [hs]
  rw [cube_parseval (fun x => indicator A x - indicator B x)]
  apply congrArg ((Fintype.card (Cube a) : ℝ) * ·)
  apply sum_support (symmDiff A B)
  intro x
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;>
    simp [indicator, Finset.mem_symmDiff, hx, hy]

end PolylogExtractors.Grid

end

/-! ## Equal Fourier energy in each order -/

section

namespace PolylogExtractors.Grid

variable {a Q r : ℕ} [NeZero a]

theorem grid_cube_card (a : ℕ) [NeZero a] : Fintype.card (Cube a) = a ^ 3 := by
  simp [Cube, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc]

/-- The unnormalized Fourier transform for each order, with frequency zero set to zero. -/
@[expose] def familySpec (S : ZMod Q × ZMod Q → Finset (Cube a)) (x : ConePoint a Q) : ℂ :=
  spec (S x.1) x.2

variable {S : ZMod Q × ZMod Q → Finset (Cube a)}

theorem family_card_le (hS : ∀ t, (S t).card = r) : r ≤ a ^ 3 := by
  rw [← hS 0, ← grid_cube_card a]
  exact Finset.card_le_univ _

theorem family_row (hS : ∀ t, (S t).card = r) (t : ZMod Q × ZMod Q) :
    ∑ v : Cube a, ‖familySpec S (t, v)‖ ^ 2 = ((r * (a ^ 3 - r) : ℕ) : ℝ) := by
  simp only [familySpec, sum_norm_spec_sq, grid_cube_card, hS, Nat.cast_mul,
    Nat.cast_sub (family_card_le hS)]

variable [NeZero Q]

/-- There are exactly Q squared rows, all with the same energy. -/
theorem family_mass (hS : ∀ t, (S t).card = r) :
    mass (familySpec S) Finset.univ = ((Q ^ 2 * (r * (a ^ 3 - r)) : ℕ) : ℝ) := by
  rw [mass, Fintype.sum_prod_type]
  simp_rw [family_row hS]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul (Q ^ 2), sq]

theorem family_mass_pos (hS : ∀ t, (S t).card = r) (hs : 0 < min r (a ^ 3 - r)) :
    0 < mass (familySpec S) Finset.univ := by
  rw [family_mass hS]
  obtain ⟨hr, hu⟩ := lt_min_iff.mp hs
  exact_mod_cast Nat.mul_pos (pow_pos (NeZero.pos Q) 2) (Nat.mul_pos hr hu)

end PolylogExtractors.Grid

end

/-! ## Total change of the pivot sets under each of the seven moves -/

section

namespace PolylogExtractors.Grid
open Module

private theorem pivot_error_bound {D N B d s : ℕ}
    (h : D ≤ N * (2 * d) + B * (2 * s)) (hd : 10000 * d ≤ s) (hB : B * 10000 ≤ N) :
    D * 10000 ≤ 4 * N * s := by
  calc
    _ ≤ (N * (2 * d) + B * (2 * s)) * 10000 := Nat.mul_le_mul_right _ h
    _ = 2 * N * (10000 * d) + 2 * s * (B * 10000) := by ring
    _ ≤ 2 * N * s + 2 * s * N :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hB)
    _ = _ := by ring

variable {K : Type*} [Field K] {a Q r d : ℕ} [NeZero a]

/-- Pivot positions of `W` in the cube ordering determined by `gridScore t`. -/
@[expose] def orderPivots (W : Submodule K (Cube a → K)) (t : ZMod Q × ZMod Q) :
    Finset (Cube a) :=
  pivots W (gridScore t)

variable [Fact Q.Prime]

private theorem grid_motion (hQ : 10000 * a ^ 6 < Q) (W : Submodule K (Cube a → K))
    (hr : finrank K W = r) (hd : finrank K (mapSum (gridMap K a) W) ≤ r + d)
    (hs : 10000 * d ≤ min r (a ^ 3 - r))
    (m : ZMod Q × ZMod Q → GridMove) (ρ : Equiv.Perm (ZMod Q × ZMod Q))
    (he : ∀ t x y, gridCarry (m t) x = gridCarry (m t) y →
      gridScore t (movePerm a (m t) x) - gridScore (ρ t) x =
        gridScore t (movePerm a (m t) y) - gridScore (ρ t) y) :
    (∑ t, (symmDiff (orderPivots W t)
      ((orderPivots W (ρ t)).image (movePerm a (m t)))).card) * 10000 ≤
        4 * Q ^ 2 * min r (a ^ 3 - r) := by
  have hW := le_mapSum_of_id (gridMap K a) ⟨none, rfl⟩ W
  have h := sum_card_symmDiff_pivots_le (gridScore (a := a))
    (fun t => movePerm a (m t)) ρ (fun t => gridCarry (m t)) hr hW hd le_rfl he
    (fun t => gridMap_part_mem W (m t))
  rw [grid_cube_card, Fintype.card_prod, ZMod.card, ← sq] at h
  exact pivot_error_bound h hs (tie_bound hQ)

theorem grid_shift_motion (hQ : 10000 * a ^ 6 < Q) (W : Submodule K (Cube a → K))
    (hr : finrank K W = r) (hd : finrank K (mapSum (gridMap K a) W) ≤ r + d)
    (hs : 10000 * d ≤ min r (a ^ 3 - r)) (j : Fin 3) :
    (∑ t : ZMod Q × ZMod Q, (symmDiff (orderPivots W t)
      ((orderPivots W t).image (cubeShift a j))).card) * 10000 ≤
        4 * Q ^ 2 * min r (a ^ 3 - r) :=
  grid_motion hQ W hr hd hs (fun _ => .inl j) (Equiv.refl _) (shift_score_eq j)

theorem grid_shear_motion (hQ : 10000 * a ^ 6 < Q) (W : Submodule K (Cube a → K))
    (hr : finrank K W = r) (hd : finrank K (mapSum (gridMap K a) W) ≤ r + d)
    (hs : 10000 * d ≤ min r (a ^ 3 - r)) (axis pos : Bool) :
    (∑ t, (symmDiff (orderPivots W t)
      ((orderPivots W (planeShear Q axis pos t)).image
        (cubeShear a axis pos (shearB axis pos t)))).card) * 10000 ≤
        4 * Q ^ 2 * min r (a ^ 3 - r) := by
  have h := grid_motion hQ W hr hd hs (chosenShear axis pos) (planeShear Q axis pos)
    (shear_score_eq (NeZero.pos Q) axis pos)
  simp only [movePerm_chosen a (NeZero.pos Q)] at h
  exact h

end PolylogExtractors.Grid

end

/-! ## Counting the total squared norm without normalization -/

section

namespace PolylogExtractors.Grid

private theorem smaller_side {N r : ℕ} (hr : r ≤ N) :
    N * min r (N - r) ≤ 2 * (r * (N - r)) := by
  calc
    _ = (r + (N - r)) * min r (N - r) := by rw [Nat.add_sub_of_le hr]
    _ ≤ r * (N - r) + (N - r) * r := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left r (min_le_right _ _))
        (Nat.mul_le_mul_left (N - r) (min_le_left _ _))
    _ = _ := by rw [mul_comm (N - r), two_mul]

/-- The smaller side gives a lower bound for the centered energy.
    This converts a sum of symmetric differences into a relative error. -/
theorem motion_ratio {N r Q D : ℕ} (hr : r ≤ N)
    (h : D * 10000 ≤ 4 * Q ^ 2 * min r (N - r)) :
    ((N * D : ℕ) : ℝ) ≤ 8 / 10000 * ((Q ^ 2 * (r * (N - r)) : ℕ) : ℝ) := by
  have hc : N * D * 10000 ≤ 8 * (Q ^ 2 * (r * (N - r))) := by
    calc
      _ = N * (D * 10000) := mul_assoc _ _ _
      _ ≤ N * (4 * Q ^ 2 * min r (N - r)) := Nat.mul_le_mul_left N h
      _ = 4 * Q ^ 2 * (N * min r (N - r)) := mul_left_comm _ _ _
      _ ≤ 4 * Q ^ 2 * (2 * (r * (N - r))) := Nat.mul_le_mul_left _ (smaller_side hr)
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  exact_mod_cast hc

end PolylogExtractors.Grid

end
