module

public import PEConeFinishCount
import Mathlib.Data.Nat.Prime.Infinite
import PECone

public section
noncomputable section

/-! # Parseval for moving sets and the exceptional order -/

section

namespace PolylogExtractors.Grid

variable {a Q r : ℕ} [NeZero a] [NeZero Q]
variable {S U : ZMod Q × ZMod Q → Finset (Cube a)}

/-- Sum Parseval's identity for equal-size sets over all orders. -/
theorem family_change (hS : ∀ t, (S t).card = r) (hU : ∀ t, (U t).card = r)
    (h : (∑ t, (symmDiff (S t) (U t)).card) * 10000 ≤ 4 * Q ^ 2 * min r (a ^ 3 - r)) :
    ∑ x, ‖familySpec S x - familySpec U x‖ ^ 2 ≤ 8 / 10000 * mass (familySpec S) Finset.univ := by
  have he (t : ZMod Q × ZMod Q) :
      ∑ v, ‖familySpec S (t, v) - familySpec U (t, v)‖ ^ 2 =
        ((a ^ 3 : ℕ) : ℝ) * ((symmDiff (S t) (U t)).card : ℝ) := by
    rw [← grid_cube_card a]
    exact sum_norm_spec_sub_sq (S t) (U t) ((hS t).trans (hU t).symm)
  rw [Fintype.sum_prod_type, family_mass hS]
  simp_rw [he]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_mul]
  exact motion_ratio (family_card_le hS) h

/-- The zero order carries one row of the common energy. -/
theorem zero_order_bound (hQa : 10000 * a ^ 6 < Q) (hS : ∀ t, (S t).card = r) :
    (∑ x : ConePoint a Q, if x.1 = 0 then ‖familySpec S x‖ ^ 2 else 0) ≤
      1 / 10000 * mass (familySpec S) Finset.univ := by
  have hq : 10000 ≤ Q ^ 2 := by
    have hp := Nat.pow_le_pow_right (NeZero.pos Q) (by decide : 1 ≤ 2)
    rw [pow_one] at hp
    have : 0 < a ^ 6 := pow_pos (NeZero.pos a) 6
    omega
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (0 : ZMod Q × ZMod Q)
    (Finset.mem_univ _)]
  · simp only [ite_true, family_row hS, family_mass hS]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast Nat.mul_le_mul_right (r * (a ^ 3 - r)) hq
  · intro t _ ht
    simp [ht]

end PolylogExtractors.Grid

end

/-! ## Linear changes of variables and translations -/

section

namespace PolylogExtractors.Grid

variable {a : ℕ} [NeZero a]

/-- A permutation with a dual permutation acts on the frequencies by its dual. -/
theorem spec_image (A : Finset (Cube a)) (e e' : Equiv.Perm (Cube a))
    (h0 : e' 0 = 0) (hd : ∀ x v, dot (e x) v = dot x (e' v)) (v : Cube a) :
    spec (A.image e) v = spec A (e' v) := by
  by_cases hv : v = 0
  · simp [hv, h0]
  have hne : e' v ≠ 0 := fun h => hv (e'.injective (h.trans h0.symm))
  simp only [spec, ite_eq_right hv, ite_eq_right hne, Finset.sum_image e.injective.injOn, hd]

/-- Translating a set multiplies its Fourier coefficient by the phase of the shift. -/
theorem spec_translate (A : Finset (Cube a)) (e : Equiv.Perm (Cube a))
    (u : Cube a) (he : ∀ x, e x = x + u) (v : Cube a) :
    spec (A.image e) v = character (dot u v) * spec A v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [spec, spec, ite_eq_right hv, ite_eq_right hv,
    Finset.sum_image e.injective.injOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : dot (x + u) v = dot u v + dot x v := by
    simp only [dot, Prod.fst_add, Prod.snd_add, add_mul]
    abel
  rw [he, h]
  exact ZMod.stdAddChar.map_add_eq_mul _ _

end PolylogExtractors.Grid

end

/-! ## Transport of the equal-size sets under the seven permutations -/

section

namespace PolylogExtractors.Grid

variable {a Q r : ℕ} [NeZero a] [NeZero Q]
variable {S : ZMod Q × ZMod Q → Finset (Cube a)}

/-- The unit shift multiplies each coefficient by its coordinate phase. -/
theorem shift_cost_le (hS : ∀ t, (S t).card = r) (j : Fin 3)
    (h : (∑ t, (symmDiff (S t) ((S t).image (cubeShift a j))).card) * 10000 ≤
      4 * Q ^ 2 * min r (a ^ 3 - r)) :
    ∑ x, shiftCost (familySpec S) j x ≤ 8 / 10000 * mass (familySpec S) Finset.univ := by
  let U := fun t => (S t).image (cubeShift a j)
  have hU (t) : (U t).card = r := by
    unfold U
    rw [Finset.card_image_of_injective _ (cubeShift a j).injective, hS]
  have he (x : ConePoint a Q) : familySpec U x =
      character (dot (unitStep a j) x.2) * familySpec S x :=
    spec_translate (S x.1) (cubeShift a j) (unitStep a j) (cubeShift_apply a j) x.2
  have hp := family_change hS hU h
  simp_rw [he] at hp
  exact hp

/-- The shear transports both the order and the frequency. -/
theorem shear_cost_le (hS : ∀ t, (S t).card = r) (axis pos : Bool)
    (h : (∑ t, (symmDiff (S t) ((S (planeShear Q axis pos t)).image
      (cubeShear a axis pos (shearB axis pos t)))).card) * 10000 ≤
      4 * Q ^ 2 * min r (a ^ 3 - r)) :
    ∑ x, ‖familySpec S x - familySpec S (shearTau a Q axis pos x)‖ ^ 2 ≤
      8 / 10000 * mass (familySpec S) Finset.univ := by
  let U := fun t => (S (planeShear Q axis pos t)).image (cubeShear a axis pos (shearB axis pos t))
  have hU (t) : (U t).card = r := by
    unfold U
    rw [Finset.card_image_of_injective _ (cubeShear a axis pos (shearB axis pos t)).injective, hS]
  have he (x : ConePoint a Q) : familySpec U x = familySpec S (shearTau a Q axis pos x) :=
    spec_image (S (planeShear Q axis pos x.1))
      (cubeShear a axis pos (shearB axis pos x.1))
      (dualShear a axis pos (shearB axis pos x.1))
      (dualShear_zero _ _ _ _) (cubeShear_dot _ _ _ _) x.2
  have hp := family_change hS hU h
  simp_rw [he] at hp
  exact hp

end PolylogExtractors.Grid

end

/-! ## The three translations force most Fourier mass onto good pairs -/

section

namespace PolylogExtractors.Grid

variable {a Q r : ℕ} [NeZero a] [NeZero Q]
variable {S : ZMod Q × ZMod Q → Finset (Cube a)}

private theorem cover (x : ConePoint a Q) :
    ‖familySpec S x‖ ^ 2 ≤
      (if x ∈ goodPairs a Q then ‖familySpec S x‖ ^ 2 else 0) +
      (if x.1 = 0 then ‖familySpec S x‖ ^ 2 else 0) +
      16 * ∑ j, shiftCost (familySpec S) j x := by
  have hc : 0 ≤ 16 * ∑ j, shiftCost (familySpec S) j x :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hg : x ∈ goodPairs a Q
  · rw [ite_eq_left hg]
    apply le_add_of_le_of_nonneg _ hc
    apply le_add_of_nonneg_right
    split
    · exact sq_nonneg _
    · exact le_rfl
  rw [ite_eq_right hg, zero_add]
  by_cases ht : x.1 = 0
  · rw [ite_eq_left ht]
    exact le_add_of_nonneg_right hc
  rw [ite_eq_right ht, zero_add]
  by_cases hv : x.2 = 0
  · rw [familySpec, hv, spec_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact hc
  exact shift_loss (familySpec S) x ht hv hg

/-- Three large-coordinate charges of 128 and one exceptional order cost 385 in ten thousand. -/
theorem good_mass_lower (hQa : 10000 * a ^ 6 < Q) (hS : ∀ t, (S t).card = r)
    (hshift : ∀ j, (∑ x, shiftCost (familySpec S) j x) ≤
      8 / 10000 * mass (familySpec S) Finset.univ) :
    (1 - 385 / 10000) * mass (familySpec S) Finset.univ ≤
      mass (familySpec S) (goodPairs a Q) := by
  have hcov := Finset.sum_le_sum (s := Finset.univ) (fun x _ => cover (S := S) x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem_eq,
    ← Finset.mul_sum, Finset.sum_comm] at hcov
  change mass (familySpec S) Finset.univ ≤ mass (familySpec S) (goodPairs a Q) + _ + _ at hcov
  have hthree := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hshift j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hthree
  linarith only [hcov, hthree, zero_order_bound hQa hS]

end PolylogExtractors.Grid

end

/-! ## The seven small-motion bounds are incompatible -/

section

namespace PolylogExtractors.Grid

/-- An equal-size family of proper nonempty sets must move under one of the
    three unit translations or one of the four shears with its order change. -/
theorem no_small_motion {a Q r : ℕ} [NeZero a] [NeZero Q]
    (ha : 2 ≤ a) (hQ : Q.Prime) (hQa : 10000 * a ^ 6 < Q)
    (S : ZMod Q × ZMod Q → Finset (Cube a))
    (hS : ∀ t, (S t).card = r) (hs : 0 < min r (a ^ 3 - r))
    (hshift : ∀ j : Fin 3,
      (∑ t, (symmDiff (S t) ((S t).image (cubeShift a j))).card) * 10000 ≤
        4 * Q ^ 2 * min r (a ^ 3 - r))
    (hshear : ∀ axis pos : Bool,
      (∑ t, (symmDiff (S t) ((S (planeShear Q axis pos t)).image
        (cubeShear a axis pos (shearB axis pos t)))).card) * 10000 ≤
        4 * Q ^ 2 * min r (a ^ 3 - r)) : False := by
  have lower := good_mass_lower hQa hS (fun j => shift_cost_le hS j (hshift j))
  have upper := good_mass_lt ha hQ hQa (familySpec S) (family_mass_pos hS hs)
    (fun axis pos => shear_cost_le hS axis pos (hshear axis pos))
  exact upper.not_ge lower

end PolylogExtractors.Grid

end

/-! ## Dimension expansion on every cube over every field -/

section

namespace PolylogExtractors.Grid
open Module

/-- The 10,634 maps are independent of the auxiliary prime and of the field.
    The prime is needed only to choose orders in the proof. -/
theorem cube_grid_gain (K : Type*) [Field K] (a : ℕ) [NeZero a]
    (W : Submodule K (Cube a → K)) :
    min (finrank K W) (Fintype.card (Cube a) - finrank K W) ≤
      10000 * (finrank K (mapSum (gridMap K a) W) - finrank K W) := by
  rw [grid_cube_card]
  let r := finrank K W
  let d := finrank K (mapSum (gridMap K a) W) - r
  change min r (a ^ 3 - r) ≤ 10000 * d
  by_contra! h
  have hs : 0 < min r (a ^ 3 - r) := (Nat.zero_le _).trans_lt h
  have ha : 2 ≤ a := by
    by_contra hn
    have he : a = 1 := by have := NeZero.ne a; omega
    rw [he, one_pow] at hs
    omega
  have hd : finrank K (mapSum (gridMap K a) W) ≤ r + d := by
    unfold d
    omega
  obtain ⟨Q, hQa, hQ⟩ := Nat.exists_infinite_primes (10000 * a ^ 6 + 1)
  let _ : Fact Q.Prime := ⟨hQ⟩
  exact no_small_motion ha hQ hQa (orderPivots W) (fun _ => card_pivots W _) hs
    (grid_shift_motion hQa W rfl hd h.le) (grid_shear_motion hQa W rfl hd h.le)

end PolylogExtractors.Grid

end

/-! ## Passing from cube maps to the binary masks on the original coordinates -/

section

namespace PolylogExtractors.Grid
open Module

variable {w a : ℕ}

private theorem act_column (K : Type) [Field K] (P : Pattern w) (i j : Fin w) (v : K) :
    act K P (Pi.single j v) i = if P i j then v else 0 := by
  change (∑ k, (if P i k then (1 : K) else 0) * (Pi.single j v : Fin w → K) k) = _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, ite_self]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable [NeZero a]

/-- The pattern selects precisely the entries of the corresponding block map. -/
theorem act_blocked_grid (e : Fin w ↪ Fin 8 × Cube a)
    (P : Option (Fin 8 × Fin 8 × GridLabel) → Pattern w)
    (hid : ∀ i j, P none i j = decide (i = j))
    (hpattern : ∀ b c l i j, P (some (b, c, l)) i j =
      if (e j).1 = b ∧ (e i).1 = c then gridEntry a l (gridCoord (e i).2) (gridCoord (e j).2)
      else false)
    (K : Type) [Field K] (l : Option (Fin 8 × Fin 8 × GridLabel)) :
    act K (P l) = blocked e (gridMap K a) l := by
  apply LinearMap.pi_ext
  intro j v
  funext i
  rw [act_column]
  rcases l with _ | ⟨b, c, l⟩
  · simp [hid, blocked, Pi.single_apply]
  rw [hpattern, blocked_single, gridMap_single]
  by_cases hb : (e j).1 = b
  · by_cases hc : (e i).1 = c <;> simp [hb, hc]
  · simp [hb]

/-- One full block and at most seven additional partial blocks suffice for the stated gain. -/
theorem blocked_grid_gain (e : Fin w ↪ Fin 8 × Cube a)
    (hfull : ∀ x : Cube a, ∃ i, e i = (0, x))
    (P : Option (Fin 8 × Fin 8 × GridLabel) → Pattern w)
    (hid : ∀ i j, P none i j = decide (i = j))
    (hpattern : ∀ b c l i j, P (some (b, c, l)) i j =
      if (e j).1 = b ∧ (e i).1 = c then gridEntry a l (gridCoord (e i).2) (gridCoord (e j).2)
      else false)
    (K : Type) [Field K] (W : Submodule K (Fin w → K)) :
    let r := finrank K W
    let W' := ⨆ l, W.map (act K (P l))
    min r (w - r) ≤ 100000 * (finrank K W' - r) := by
  have he : (fun l => act K (P l)) = blocked e (gridMap K a) :=
    funext (act_blocked_grid e P hid hpattern K)
  have h := block_gain e 0 hfull (Fintype.card_fin 8).le (gridMap K a)
    ⟨none, rfl⟩ (cube_grid_gain K a) W
  rw [Fintype.card_fin, ← he] at h
  exact h.trans (Nat.mul_le_mul_right _ (by decide : 80001 ≤ 100000))

end PolylogExtractors.Grid

end

/-! ## A uniform list of dimension expanders over every field -/

section

namespace PolylogExtractors.Grid

/-- The same block layout works for every field, without a change of basis
depending on the field, its characteristic, or the subspace being tested. -/
theorem expansion : DimensionExpansion := by
  apply grid_entries_finish
  intro w hw K _ W
  obtain ⟨a,ha,e,hfull,hpattern⟩ := block_geometry w hw
  let _ : NeZero a := ⟨ha.ne'⟩
  exact blocked_grid_gain e hfull (blockPattern w) (blockPattern_none w) hpattern K W

end PolylogExtractors.Grid

end

/-! ## Path codes and the linear maps they select -/

section

open Module

namespace PolylogExtractors.Directions

/-- Width after j steps of a path of length s with final width m. -/
@[expose] def width (m s j : ℕ) := m * 2^(s-j)

theorem width_end (m s : ℕ) : width m s s = m := by simp [width]

theorem width_next {s j : ℕ} (m : ℕ) (hj : j < s) :
    width m s j = 2 * width m s (j+1) := by
  unfold width
  rw [show s - j = s - (j + 1) + 1 by omega, pow_succ, ← Nat.mul_assoc,
    Nat.mul_comm _ 2]

theorem width_pos {m : ℕ} (hm : 0 < m) (s j : ℕ) : 0 < width m s j :=
  Nat.mul_pos hm (Nat.pow_pos (by decide))

/-- A list of grid patterns at each width. -/
abbrev Family (d : ℕ) := (w : ℕ) → Fin d → Grid.Pattern w

variable {d : ℕ} [NeZero d]

/-- Steps are read from the least significant digit upwards. -/
@[expose] def path (P : Family d) (n m s z : ℕ) : (j : ℕ) → Lin n (width m s j)
  | 0 => strip n (width m s 0) 0
  | j+1 => (half (width m s j) (P (width m s (j+1))) (Place.get (d+2) z j)).comp
      (path P n m s z j)

theorem path_prefix (P : Family d) (n m s z j b : ℕ) :
    path P n m s (z + (d+2)^j * b) j = path P n m s z j := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    simp only [path]
    rw [pow_succ, Nat.mul_assoc, ih]
    rw [Place.get, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
      Nat.add_mul_mod_self_left]
    rfl

theorem path_extend (P : Family d) (n m s : ℕ) {z j : ℕ} (hz : z < (d+2)^j)
    (b : Fin (d+2)) :
    path P n m s (z + (d+2)^j * b.val) (j+1) =
      (half (width m s j) (P (width m s (j+1))) b.val).comp (path P n m s z j) := by
  rw [path, path_prefix, Place.get, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hz),
    Nat.div_eq_of_lt hz, Nat.zero_add, Nat.mod_eq_of_lt b.isLt]

theorem code_bound {z j B : ℕ} (hz : z < B^j) (b : Fin B) :
    z + B^j * b.val < B^(j+1) := by
  calc
    _ < B^j + B^j * b.val := Nat.add_lt_add_right hz _
    _ = B^j * (b.val+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ b.isLt

theorem pad_rank (P : Family d) {n m s : ℕ} (h : n ≤ width m s 0)
    (U : Submodule (ZMod 2) (Word n)) :
    finrank (ZMod 2) (U.map (path P n m s 0 0)) = finrank (ZMod 2) U := by
  have e := LinearMap.finrank_range_of_inj
    (f := (strip n (width m s 0) 0).comp U.subtype)
    ((strip_injective h).comp U.subtype_injective)
  rw [LinearMap.range_comp, Submodule.range_subtype] at e
  exact e

end PolylogExtractors.Directions

end
