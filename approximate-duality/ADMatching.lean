module

public import ADLog
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Matching vector families from approximate duality

Section 6 of the manuscript derives Theorem 1.3 (`matching`) from Theorem 1.2 (`duality`).
For a matching family put `M i j = u i · v j`. For each frequency `a` we track the size of the
column span of the principal submatrix of `a • M` on the current index set. A biased frequency
exists while the index set has at least `2m` elements. Either a class of repeated columns or a
triangular block from the constant rectangle given by `duality` lowers the log size of that span,
and the losses are charged against the potential `∑ a, K * √(log size)`.

The route differs from print in bookkeeping only. Print tracks column spans modulo each divisor
`r` of `m`. Here the span of `a • M` inside `(ZMod m)^ι` is tracked for each frequency `a`. When
`a` has order `r` this span is isomorphic to the span modulo `r`, so the log sizes agree, and
summing over `m` frequencies instead of the divisors changes only constants. The per-divisor
geometric sums of print are replaced by the potential above with `K = 16 m ^ C √(log₂ (2m))`.
Each step loses at most the drop of the potential (`charge_small`, `charge_large`) and
`card_le_of_descent` adds the charges by strong induction. As in print, `duality` is applied
with `q = m` and `h = log₂ (2m)`. The second group is realised as the dot-product functionals
restricted to the span (`DualSpan`). The frequency sits in the columns instead of the rows.
The final exponent is `C + 9` for a duality exponent `C`.
-/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-! ## The standard character of `ZMod m` -/

/-- The standard character `t ↦ exp (2πi t / m)` of `ZMod m`. -/
def phase (m : ℕ) [NeZero m] (t : ZMod m) : ℂ := ZMod.stdAddChar t

section Phase

variable {m : ℕ} [NeZero m]

/-- The phase is additive-to-multiplicative. -/
theorem phase_add (s t : ZMod m) : phase m (s + t) = phase m s * phase m t :=
  AddChar.map_add_eq_mul _ s t

/-- The phase of zero is one. -/
theorem phase_zero : phase m 0 = 1 := AddChar.map_zero_eq_one _

/-- The phase separates residues. -/
theorem phase_injective : Function.Injective (phase m) := ZMod.injective_stdAddChar

/-- The phase is one exactly at zero. -/
theorem phase_eq_one_iff {t : ZMod m} : phase m t = 1 ↔ t = 0 :=
  ⟨fun h => phase_injective (h.trans phase_zero.symm), fun h => h ▸ phase_zero⟩

/-- The phase has modulus one. -/
theorem norm_phase (t : ZMod m) : ‖phase m t‖ = 1 := by
  simp [phase, ZMod.stdAddChar_apply]

/-- Orthogonality: summing the phase over all frequencies detects zero. -/
theorem sum_phase_mul (t : ZMod m) :
    ∑ a : ZMod m, phase m (a * t) = if t = 0 then (m : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod m) ℂ)) t
    (ZMod.isPrimitive_stdAddChar m)
  simpa [phase, ZMod.card, apply_ite] using this

end Phase

/-! ## Uniform index laws -/

section Uniform

variable {ι X : Type} [Fintype X]

/-- The law of `φ j` when `j` is drawn uniformly from the nonempty finite set `S`. -/
def uniformImage (S : Finset ι) (hS : S.Nonempty) (φ : ι → X) : Law X where
  mass x := ∑ j ∈ S, if φ j = x then ((S.card : ℝ))⁻¹ else 0
  nonneg x := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  total := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hS.card_pos.ne')

/-- Real expectations under a uniform index law. -/
theorem uniformImage_sum_mul (S : Finset ι) (hS : S.Nonempty) (φ : ι → X) (F : X → ℝ) :
    ∑ x, (uniformImage S hS φ).mass x * F x = ((S.card : ℝ))⁻¹ * ∑ j ∈ S, F (φ j) := by
  simp only [uniformImage, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]

/-- Complex expectations under a uniform index law. -/
theorem uniformImage_sum_mul_complex (S : Finset ι) (hS : S.Nonempty) (φ : ι → X) (F : X → ℂ) :
    ∑ x, ((uniformImage S hS φ).mass x : ℂ) * F x = ((S.card : ℂ))⁻¹ * ∑ j ∈ S, F (φ j) := by
  simp only [uniformImage, Complex.ofReal_sum, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_zero, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]

/-- The mass of a coset under a uniform index law is the proportion of indices landing in it. -/
theorem cosetMass_uniformImage [AddCommGroup X] (S : Finset ι) (hS : S.Nonempty) (φ : ι → X)
    (H : AddSubgroup X) (x₀ : X) :
    cosetMass (uniformImage S hS φ) H x₀ =
      ((S.card : ℝ))⁻¹ * (S.filter fun j => φ j - x₀ ∈ H).card := by
  have h : cosetMass (uniformImage S hS φ) H x₀ =
      ∑ z, (uniformImage S hS φ).mass z * (if z - x₀ ∈ H then 1 else 0) := by
    simp only [cosetMass, mul_ite, mul_one, mul_zero]
  rw [h, uniformImage_sum_mul, Finset.sum_boole]

end Uniform

/-! ## Column spans of principal submatrices -/

section ColSpan

variable {ι : Type} {m : ℕ}

/-- Column `j` of the principal submatrix of `a • M` on the rows `S`, padded by zeros. -/
def column (M : ι → ι → ZMod m) (a : ZMod m) (S : Finset ι) (j : ι) : ι → ZMod m :=
  fun i => if i ∈ S then a * M i j else 0

/-- The column span of the principal submatrix of `a • M` on `S`. -/
def colSpan (M : ι → ι → ZMod m) (a : ZMod m) (S : Finset ι) : AddSubgroup (ι → ZMod m) :=
  AddSubgroup.closure (column M a S '' ↑S)

/-- Restriction of a vector to the coordinates in `T`, padded by zeros. -/
def restrictTo (T : Finset ι) : (ι → ZMod m) →+ (ι → ZMod m) where
  toFun f i := if i ∈ T then f i else 0
  map_zero' := by funext i; simp
  map_add' f g := by funext i; by_cases h : i ∈ T <;> simp [h]

variable (M : ι → ι → ZMod m) (a : ZMod m)

/-- Each column of the principal submatrix lies in its column span. -/
theorem column_mem_colSpan {S : Finset ι} {j : ι} (hj : j ∈ S) :
    column M a S j ∈ colSpan M a S :=
  AddSubgroup.subset_closure ⟨j, hj, rfl⟩

/-- Restricting a column to a smaller row set gives the column of the smaller submatrix. -/
theorem restrictTo_column {S T : Finset ι} (hT : T ⊆ S) (j : ι) :
    restrictTo T (column M a S j) = column M a T j := by
  funext i
  by_cases hi : i ∈ T
  · simp [restrictTo, column, hi, hT hi]
  · simp [restrictTo, column, hi]

/-- Restriction to a subset projects the column span onto a group containing the new span. -/
theorem colSpan_le_map {S T : Finset ι} (hT : T ⊆ S) :
    colSpan M a T ≤ (colSpan M a S).map (restrictTo T) := by
  rw [colSpan, AddSubgroup.closure_le]
  rintro _ ⟨j, hj, rfl⟩
  exact AddSubgroup.mem_map.2
    ⟨column M a S j, column_mem_colSpan M a (hT hj), restrictTo_column M a hT j⟩

/-- A homomorphic image of a finite subgroup is no larger. -/
theorem card_map_le {G G' : Type} [AddGroup G] [AddGroup G'] (f : G →+ G') (H : AddSubgroup G)
    [Finite H] : Nat.card (H.map f) ≤ Nat.card H := by
  refine Nat.card_le_card_of_surjective
    (fun x : H => (⟨f x, AddSubgroup.mem_map_of_mem f x.2⟩ : H.map f)) ?_
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The column span is trivial exactly when `a • M` vanishes on `S × S`. -/
theorem colSpan_eq_bot_iff (S : Finset ι) :
    colSpan M a S = ⊥ ↔ ∀ i ∈ S, ∀ j ∈ S, a * M i j = 0 := by
  constructor
  · intro h i hi j hj
    have hmem := column_mem_colSpan M a hj
    rw [h, AddSubgroup.mem_bot] at hmem
    simpa [column, hi] using congrFun hmem i
  · intro h
    rw [eq_bot_iff, colSpan, AddSubgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, AddSubgroup.mem_bot]
    funext i
    by_cases hi : i ∈ S
    · simp [column, hi, h i hi j hj]
    · simp [column, hi]

/-- A trivial column span has log size zero. -/
theorem logSize_colSpan_of_eq_bot {S : Finset ι} (h : colSpan M a S = ⊥) :
    logSize (colSpan M a S) = 0 := by
  rw [logSize, h, AddSubgroup.card_bot, Nat.cast_one, bits_one]

variable [Fintype ι] [NeZero m]

/-- Column spans never grow under restriction to a subset. -/
theorem card_colSpan_mono {S T : Finset ι} (hT : T ⊆ S) :
    Nat.card (colSpan M a T) ≤ Nat.card (colSpan M a S) :=
  (AddSubgroup.card_le_of_le (colSpan_le_map M a hT)).trans (card_map_le _ _)

/-- The log size of the column span is monotone in the index set. -/
theorem logSize_colSpan_mono {S T : Finset ι} (hT : T ⊆ S) :
    logSize (colSpan M a T) ≤ logSize (colSpan M a S) :=
  bits_le_bits (by exact_mod_cast Nat.card_pos) (by exact_mod_cast card_colSpan_mono M a hT)

/-- The log size of a column span is nonnegative. -/
theorem logSize_colSpan_nonneg (S : Finset ι) : 0 ≤ logSize (colSpan M a S) :=
  bits_nonneg (by exact_mod_cast Nat.card_pos)

/-- A column span of log size zero is trivial. -/
theorem colSpan_eq_bot_of_logSize {S : Finset ι} (h : logSize (colSpan M a S) ≤ 0) :
    colSpan M a S = ⊥ := by
  rw [← AddSubgroup.card_eq_one]
  by_contra hne
  have h2 : 2 ≤ Nat.card (colSpan M a S) := by
    have := (Nat.card_pos (α := colSpan M a S))
    omega
  have := one_le_bits (x := (Nat.card (colSpan M a S) : ℝ)) (by exact_mod_cast h2)
  rw [logSize] at h
  linarith

/-- **Triangular block** (Bhowmick, Dvir and Lovett, Claim 6.5). If `a • M` takes a constant
value on `I × J` for disjoint `I, J ⊆ S`, then the column spans on `I` and on `J` have orders
multiplying to at most `m` times the order of the column span on `S`. Subtracting the constant
block changes the span on `I ∪ J` by a cyclic group, and the result projects onto the span on
`I` with kernel containing the span on `J`. -/
theorem card_mul_card_colSpan_le {S I J : Finset ι} (hI : I ⊆ S) (hJ : J ⊆ S)
    (hIJ : Disjoint I J) (c : ZMod m) (hc : ∀ i ∈ I, ∀ j ∈ J, a * M i j = c) :
    Nat.card (colSpan M a I) * Nat.card (colSpan M a J) ≤ m * Nat.card (colSpan M a S) := by
  set z : ι → ZMod m := fun i => if i ∈ I then c else 0 with hz
  set W := colSpan M a (I ∪ J) with hW
  set Z := AddSubgroup.zmultiples z with hZ
  have hA : ∀ x : colSpan M a I, ∃ w : W, restrictTo I (w : ι → ZMod m) = x := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw, hwx⟩ :=
      AddSubgroup.mem_map.1 (colSpan_le_map M a Finset.subset_union_left hx)
    exact ⟨⟨w, hw⟩, hwx⟩
  have hJle : colSpan M a J ≤ W ⊔ Z := by
    rw [colSpan, AddSubgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    have heq : column M a J j = column M a (I ∪ J) j - z := by
      funext i
      by_cases hiI : i ∈ I
      · have hiJ : i ∉ J := Finset.disjoint_left.1 hIJ hiI
        simp [column, hz, hiI, hiJ, hc i hiI j hj]
      · by_cases hiJ : i ∈ J
        · simp [column, hz, hiI, hiJ]
        · simp [column, hz, hiI, hiJ]
    rw [SetLike.mem_coe, heq]
    exact AddSubgroup.sub_mem _
      (AddSubgroup.mem_sup_left (column_mem_colSpan M a (Finset.mem_union_right I hj)))
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples z))
  have hB : ∀ y : colSpan M a J, ∃ (w : W) (t : Z), (w : ι → ZMod m) + t = y := by
    rintro ⟨y, hy⟩
    obtain ⟨w, hw, t, ht, hwt⟩ := AddSubgroup.mem_sup.1 (hJle hy)
    exact ⟨⟨w, hw⟩, ⟨t, ht⟩, hwt⟩
  have hJker : ∀ y ∈ colSpan M a J, restrictTo I y = 0 := by
    have hle : colSpan M a J ≤ (restrictTo I).ker := by
      rw [colSpan, AddSubgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
      funext i
      by_cases hiI : i ∈ I
      · have hiJ : i ∉ J := Finset.disjoint_left.1 hIJ hiI
        simp [restrictTo, column, hiI, hiJ]
      · simp [restrictTo, hiI]
    exact fun y hy => hle hy
  choose lift hlift using hA
  choose wJ tJ hwt using hB
  let F : colSpan M a I × colSpan M a J → W × Z := fun p => (lift p.1 + wJ p.2, tJ p.2)
  have hF : Function.Injective F := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := congrArg (fun w : W => (w : ι → ZMod m)) h1
    have h2' := congrArg (fun t : Z => (t : ι → ZMod m)) h2
    simp only [AddSubgroup.coe_add] at h1' h2'
    have hsum : (lift x₁ : ι → ZMod m) + y₁ = lift x₂ + y₂ := by
      rw [← hwt y₁, ← hwt y₂, ← add_assoc, ← add_assoc, h1', h2']
    have hx : x₁ = x₂ := by
      have := congrArg (restrictTo I) hsum
      simp only [map_add, hlift, hJker _ y₁.2, hJker _ y₂.2, add_zero] at this
      exact Subtype.ext this
    subst hx
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hsum))
  have hcardZ : Nat.card Z ≤ m := by
    rw [hZ, Nat.card_zmultiples]
    refine addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero (NeZero.ne m)) ?_
    funext i
    simp [nsmul_eq_mul]
  calc Nat.card (colSpan M a I) * Nat.card (colSpan M a J)
      = Nat.card (colSpan M a I × colSpan M a J) := (Nat.card_prod _ _).symm
    _ ≤ Nat.card (W × Z) := Nat.card_le_card_of_injective F hF
    _ = Nat.card W * Nat.card Z := Nat.card_prod _ _
    _ ≤ Nat.card (colSpan M a S) * m :=
        Nat.mul_le_mul (card_colSpan_mono M a (Finset.union_subset hI hJ)) hcardZ
    _ = m * Nat.card (colSpan M a S) := mul_comm _ _

/-- **Repeated columns.** Some class of equal columns of `a • M` on `S` has at least
`|S| / |span|` elements. If the diagonal of `M` vanishes, then `a • M` vanishes on that class. -/
theorem exists_repeated_columns (hdiag : ∀ i, M i i = 0) (S : Finset ι) :
    ∃ T ⊆ S, S.card ≤ Nat.card (colSpan M a S) * T.card ∧ colSpan M a T = ⊥ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨∅, subset_rfl, by simp, ?_⟩
    rw [colSpan_eq_bot_iff]
    simp
  set t := S.image (column M a S) with ht
  have htS : ∀ x ∈ t, x ∈ colSpan M a S := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact column_mem_colSpan M a hj
  have htcard : t.card ≤ Nat.card (colSpan M a S) := by
    calc t.card = Nat.card t := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ Nat.card (colSpan M a S) :=
          Nat.card_le_card_of_injective (fun x : t => (⟨x.1, htS x.1 x.2⟩ : colSpan M a S))
            (fun x y h => Subtype.ext (by simpa using h))
  obtain ⟨b, -, hle⟩ :
      ∃ b ∈ t, S.card ≤ t.card * (S.filter fun j => column M a S j = b).card := by
    apply Finset.exists_le_of_sum_le (hS.image _)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← Finset.card_eq_sum_card_image,
      mul_comm]
  refine ⟨S.filter fun j => column M a S j = b, Finset.filter_subset _ _,
    le_trans hle (Nat.mul_le_mul_right _ htcard), ?_⟩
  rw [colSpan_eq_bot_iff]
  intro i hi j hj
  simp only [Finset.mem_filter] at hi hj
  have := congrFun (hj.2.trans hi.2.symm) i
  simpa [column, hi.1, hdiag] using this

omit [Fintype ι] in
/-- **A biased frequency.** If `S` has at least `2m` elements and `M` vanishes exactly on the
diagonal, some frequency `a` satisfies `Re ∑_{i,j ∈ S} phase (a M i j) ≤ -|S|² / (2m)`. The sum
over all frequencies is `m |S|`, while the zero frequency contributes `|S|²`. -/
theorem exists_biased_frequency (hm : 2 ≤ m) (hM : ∀ i j, M i j = 0 ↔ i = j)
    (S : Finset ι) (hS : 2 * m ≤ S.card) :
    ∃ a : ZMod m,
      (∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j)).re ≤ -(S.card : ℝ) ^ 2 / (2 * m) := by
  set s : ℝ := (S.card : ℝ) with hs_def
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 2 * (m : ℝ) ≤ s := by rw [hs_def]; exact_mod_cast hS
  set T : ZMod m → ℂ := fun a => ∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j) with hT
  have htotal : ∑ a, T a = (m : ℂ) * s := by
    calc ∑ a, T a = ∑ i ∈ S, ∑ j ∈ S, ∑ a : ZMod m, phase m (a * M i j) := by
          simp only [hT]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ S, ∑ j ∈ S, if i = j then (m : ℂ) else 0 := by
          simp only [sum_phase_mul, hM]
      _ = (m : ℂ) * s := by
          simp [Finset.sum_ite_eq, hs_def, mul_comm]
  have hre : ∑ a, (T a).re = m * s := by
    have := congrArg Complex.re htotal
    rw [Complex.re_sum] at this
    rw [this]
    simp
  have h0 : (T 0).re = s ^ 2 := by
    simp [hT, phase_zero, hs_def, sq]
  have hne : (Finset.univ.erase (0 : ZMod m)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
    omega
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ∑ _a ∈ Finset.univ.erase (0 : ZMod m), (-s ^ 2 / (2 * m)) <
      ∑ a ∈ Finset.univ.erase (0 : ZMod m), (T a).re :=
    Finset.sum_lt_sum_of_nonempty hne fun a _ => hcon a
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
    Finset.sum_erase_eq_sub (f := fun a => (T a).re) (Finset.mem_univ _), hre, h0] at hlt
  have hm0 : (0 : ℝ) < m := by linarith
  set q := s ^ 2 / (2 * m) with hq_def
  have hq : q * (2 * m) = s ^ 2 := div_mul_cancel₀ _ (by positivity)
  have h1 : ((m : ℝ) + 1) * q < m * s := by
    have : ((m : ℝ) - 1) * (-s ^ 2 / (2 * m)) = -(((m : ℝ) - 1) * q) := by
      rw [hq_def, neg_div, mul_neg]
    rw [this] at hlt
    nlinarith
  have h2 : ((m : ℝ) + 1) * s ^ 2 < 2 * m * (m * s) := by
    rw [← hq]
    nlinarith
  have hs0 : 0 ≤ ((m : ℝ) + 1) * s := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs hs0]

end ColSpan

/-! ## Applying approximate duality to a column span -/

/-- The conclusion of `duality` for a fixed constant `C`. -/
def DualityWith (C : ℝ) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ∀ (F B : Type) [Fintype F] [Fintype B] [AddCommGroup F] [AddCommGroup B],
      (∀ x : F, q • x = 0) → ∀ e : F → B → ℂ, perfect e →
      ∀ (p : Law F) (r : Law B) (f : F → ℂ) (g : B → ℂ) (h : ℝ),
      let n := bits (Fintype.card F)
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) → 0 ≤ h → h ≤ n →
      (h < 1 → (∀ x, f x = 1) ∧ (∀ y, g y = 1)) →
      (2 : ℝ) ^ (-h) ≤
        ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖ →
      rectangle p r e ((q : ℝ) ^ C * Real.sqrt (n * h))

/-- `duality` asserts `DualityWith C` for some `C ≥ 1`. -/
theorem duality_iff : duality ↔ (∃ C : ℝ, 1 ≤ C ∧ DualityWith C) := Iff.rfl

section Pairing

variable {ι : Type} [Fintype ι] {m : ℕ}

/-- The functionals `x ↦ ∑ i, x i * y i` on a subgroup `W` of `(ZMod m)^ι`. -/
def dualMap (W : AddSubgroup (ι → ZMod m)) : (ι → ZMod m) →+ (W → ZMod m) where
  toFun y x := ∑ i, (x : ι → ZMod m) i * y i
  map_zero' := by funext x; simp
  map_add' y y' := by funext x; simp [mul_add, Finset.sum_add_distrib]

/-- The character group of `W`, realized by the restricted dot-product functionals. -/
abbrev DualSpan (W : AddSubgroup (ι → ZMod m)) : Type := (dualMap W).range

variable [NeZero m]

/-- The pairing of `W` with `DualSpan W` through the standard character. -/
def spanPairing (W : AddSubgroup (ι → ZMod m)) (x : W) (y : DualSpan W) : ℂ :=
  phase m ((y : W → ZMod m) x)

/-- The pairing of a subgroup of `(ZMod m)^ι` with its restricted functionals is perfect. -/
theorem perfect_spanPairing (W : AddSubgroup (ι → ZMod m)) : perfect (spanPairing W) := by
  refine ⟨fun x y => norm_phase _, ?_, ?_, ?_, ?_⟩
  · rintro x x' ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.1 hw
    simp only [spanPairing, dualMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
      Pi.add_apply, add_mul, Finset.sum_add_distrib, phase_add]
  · rintro x ⟨y, hy⟩ ⟨y', hy'⟩
    exact phase_add (y x) (y' x)
  · intro x hx
    apply Subtype.ext
    funext i
    have := hx ⟨dualMap W (Pi.single i 1), AddMonoidHom.mem_range.2 ⟨_, rfl⟩⟩
    rw [spanPairing, phase_eq_one_iff] at this
    simpa [dualMap, Pi.single_apply] using this
  · rintro ⟨y, hy⟩ hy1
    apply Subtype.ext
    funext x
    exact phase_eq_one_iff.1 (hy1 x)

/-- **Constant block from duality.** Suppose the phases of `a • M` on `S × S` have bias at least
`1 / (2m)` and the column span has log size at least `log₂ (2m)`. Then approximate duality gives
row and column sets `I, J ⊆ S` on which `a • M` is constant, each keeping a `2 ^ (-L)` fraction
of `S`, where `L = m ^ C √(log₂ |span| · log₂ (2m))`. The column span is the first group, with a
uniform column as the first draw. A uniform row gives the coordinate functional as the second. -/
theorem exists_const_block {C : ℝ} (hdual : DualityWith C) (hm : 2 ≤ m) (M : ι → ι → ZMod m)
    (a : ZMod m) (S : Finset ι) (hS : S.Nonempty)
    (hbias : (S.card : ℝ) ^ 2 / (2 * m) ≤ ‖∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j)‖)
    (hb : bits (2 * m) ≤ logSize (colSpan M a S)) :
    ∃ I ⊆ S, ∃ J ⊆ S, ∃ c : ZMod m,
      (2 : ℝ) ^ (-((m : ℝ) ^ C * Real.sqrt (logSize (colSpan M a S) * bits (2 * m)))) *
          S.card ≤ I.card ∧
      (2 : ℝ) ^ (-((m : ℝ) ^ C * Real.sqrt (logSize (colSpan M a S) * bits (2 * m)))) *
          S.card ≤ J.card ∧
      ∀ i ∈ I, ∀ j ∈ J, a * M i j = c := by
  set W := colSpan M a S with hW
  let colVec : ι → W := fun j =>
    if h : j ∈ S then ⟨column M a S j, column_mem_colSpan M a h⟩ else 0
  let rowVec : ι → DualSpan W := fun i =>
    ⟨dualMap W (Pi.single i 1), AddMonoidHom.mem_range.2 ⟨_, rfl⟩⟩
  have hpair : ∀ i ∈ S, ∀ j ∈ S,
      spanPairing W (colVec j) (rowVec i) = phase m (a * M i j) := by
    intro i hi j hj
    simp [spanPairing, colVec, rowVec, hj, dualMap, column, hi, Pi.single_apply]
  set p := uniformImage S hS colVec with hp
  set r := uniformImage S hS rowVec with hr
  have hq : ∀ x : W, m • x = 0 := by
    intro x
    apply Subtype.ext
    funext i
    simp [nsmul_eq_mul]
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hsum : ∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * (fun _ : W => (1 : ℂ)) x *
      (fun _ : DualSpan W => (1 : ℂ)) y * spanPairing W x y =
      ((S.card : ℂ))⁻¹ * ((S.card : ℂ))⁻¹ * ∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j) := by
    calc _ = ∑ x, (p.mass x : ℂ) * ∑ y, (r.mass y : ℂ) * spanPairing W x y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = ((S.card : ℂ))⁻¹ * ∑ j ∈ S,
            ((S.card : ℂ))⁻¹ * ∑ i ∈ S, spanPairing W (colVec j) (rowVec i) := by
          rw [hp, uniformImage_sum_mul_complex]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [hr, uniformImage_sum_mul_complex]
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc]
          congr 1
          exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpair i hi j hj
  have hn : bits (Fintype.card W) = logSize W := by rw [logSize, Nat.card_eq_fintype_card]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2 * m := by positivity
  have hbits : 0 ≤ bits (2 * m) := bits_nonneg (by linarith)
  have hbias' : (2 : ℝ) ^ (-bits (2 * m)) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y *
      (fun _ : W => (1 : ℂ)) x * (fun _ : DualSpan W => (1 : ℂ)) y * spanPairing W x y‖ := by
    rw [hsum, Real.rpow_neg zero_le_two, rpow_bits h2m, norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast]
    calc (2 * (m : ℝ))⁻¹ =
          (S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹ * ((S.card : ℝ) ^ 2 / (2 * m)) := by
          field_simp
      _ ≤ _ := by gcongr
  have hrect := hdual m hm W (DualSpan W) hq (spanPairing W) (perfect_spanPairing W) p r
    (fun _ => 1) (fun _ => 1) (bits (2 * m)) (fun _ => by simp) (fun _ => by simp) hbits
    (by rw [hn]; exact hb) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) hbias'
  obtain ⟨H, K, x₀, y₀, hpH, hrK, hconst⟩ := hrect
  rw [hn, hp, cosetMass_uniformImage] at hpH
  rw [hn, hr, cosetMass_uniformImage] at hrK
  set J := S.filter fun j => colVec j - x₀ ∈ H with hJ
  set I := S.filter fun i => rowVec i - y₀ ∈ K with hI
  have hIJ : ∀ i ∈ I, ∀ j ∈ J, phase m (a * M i j) = spanPairing W x₀ y₀ := by
    intro i hi j hj
    rw [hI, Finset.mem_filter] at hi
    rw [hJ, Finset.mem_filter] at hj
    rw [← hpair i hi.1 j hj.1]
    exact hconst _ _ hj.2 hi.2
  obtain ⟨c, hc⟩ : ∃ c : ZMod m, ∀ i ∈ I, ∀ j ∈ J, a * M i j = c := by
    by_cases hκ : ∃ c, phase m c = spanPairing W x₀ y₀
    · obtain ⟨c, hc⟩ := hκ
      exact ⟨c, fun i hi j hj => phase_injective ((hIJ i hi j hj).trans hc.symm)⟩
    · exact ⟨0, fun i hi j hj => absurd ⟨_, hIJ i hi j hj⟩ hκ⟩
  refine ⟨I, Finset.filter_subset _ _, J, Finset.filter_subset _ _, c, ?_, ?_, hc⟩
  · have := mul_le_mul_of_nonneg_right hrK hs0.le
    rwa [mul_comm ((S.card : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one] at this
  · have := mul_le_mul_of_nonneg_right hpH hs0.le
    rwa [mul_comm ((S.card : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one] at this

end Pairing

/-! ## Charging the descent -/

/-- The charging rate `K = 16 m ^ C √(log₂ (2m))` of the potential `∑ a, K √(log size)`. -/
def chargeRate (m : ℕ) (C : ℝ) : ℝ := 16 * ((m : ℝ) ^ C * Real.sqrt (bits (2 * m)))

/-- A square root of a number at least one is at least one. -/
theorem one_le_sqrt_of_one_le {y : ℝ} (hy : 1 ≤ y) : 1 ≤ Real.sqrt y := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hy

/-- A square root of a number at least one is at most the number. -/
theorem sqrt_le_self_of_one_le {y : ℝ} (hy : 1 ≤ y) : Real.sqrt y ≤ y := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

section Charge

variable {m : ℕ}

/-- The charging rate is nonnegative. -/
theorem chargeRate_nonneg (C : ℝ) : 0 ≤ chargeRate m C := by
  unfold chargeRate
  positivity

/-- **Charging a small step.** A step that removes a span of log size `b ≤ 2 log₂ (2m)` at a
cost of `b` bits is paid for by the drop `K √b` of the potential. -/
theorem charge_small {C : ℝ} (hC : 0 ≤ C) (hm : 2 ≤ m) {b s t : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ 2 * bits (2 * m)) (ht : 0 ≤ t) (hst : s ≤ 2 ^ b * t) :
    s ≤ 2 ^ (chargeRate m C * Real.sqrt b - chargeRate m C * Real.sqrt 0) * t := by
  rw [Real.sqrt_zero, mul_zero, sub_zero]
  refine hst.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) ht)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hP : 1 ≤ (m : ℝ) ^ C := Real.one_le_rpow (by linarith) hC
  have hsq : 0 ≤ Real.sqrt (bits (2 * m)) := Real.sqrt_nonneg _
  have hsb : Real.sqrt b ≤ 2 * Real.sqrt (bits (2 * m)) := by
    calc Real.sqrt b ≤ Real.sqrt (2 ^ 2 * bits (2 * m)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (bits (2 * m)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold chargeRate
  calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb0).symm
    _ ≤ (2 * Real.sqrt (bits (2 * m))) * Real.sqrt b :=
        mul_le_mul_of_nonneg_right hsb (Real.sqrt_nonneg _)
    _ ≤ 16 * ((m : ℝ) ^ C * Real.sqrt (bits (2 * m))) * Real.sqrt b := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        nlinarith

/-- **Charging a large step.** A step that shrinks a span of log size `b > 2 log₂ (2m)` to log
size at most `3b/4` at a cost of `L + 1` bits, where `L = m ^ C √(b log₂ (2m))`, is paid for by
the drop `K (√b - √b')` of the potential, which is at least `2L`. -/
theorem charge_large {C : ℝ} (hC : 0 ≤ C) (hm : 2 ≤ m) {b b' s t : ℝ}
    (hb : 2 * bits (2 * m) < b) (hb'b : b' ≤ 3 / 4 * b) (ht : 0 ≤ t)
    (hst : s ≤ 2 ^ ((m : ℝ) ^ C * Real.sqrt (b * bits (2 * m)) + 1) * t) :
    s ≤ 2 ^ (chargeRate m C * Real.sqrt b - chargeRate m C * Real.sqrt b') * t := by
  refine hst.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) ht)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hB : 1 ≤ bits (2 * m) := one_le_bits (by linarith)
  have hP : 1 ≤ (m : ℝ) ^ C := Real.one_le_rpow (by linarith) hC
  have hb0 : 0 ≤ b := by linarith
  have hsB : 1 ≤ Real.sqrt (bits (2 * m)) := one_le_sqrt_of_one_le hB
  have hsb : 1 ≤ Real.sqrt b := one_le_sqrt_of_one_le (by linarith)
  have hsb' : Real.sqrt b' ≤ 7 / 8 * Real.sqrt b := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hb0]
    linarith
  have hPy : 1 ≤ (m : ℝ) ^ C * Real.sqrt (bits (2 * m)) := by nlinarith
  have hPyx : 1 ≤ (m : ℝ) ^ C * Real.sqrt (bits (2 * m)) * Real.sqrt b := by nlinarith
  have hPy0 : 0 ≤ 16 * ((m : ℝ) ^ C * Real.sqrt (bits (2 * m))) := by linarith
  rw [Real.sqrt_mul hb0]
  unfold chargeRate
  nlinarith [mul_le_mul_of_nonneg_left hsb' hPy0]

/-- **One step of the descent.** If `M` vanishes exactly on the diagonal and `S` has at least
`2m` elements, some frequency `a` and a proper subset `T ⊂ S` satisfy
`|S| ≤ 2 ^ (K √b_a(S) - K √b_a(T)) |T|`, where `b_a` is the log size of the column span of
`a • M` and `K = chargeRate m C`. A class of repeated columns handles a small span, and a
triangular block from approximate duality handles a large one. -/
theorem descent_step {C : ℝ} (hC : 0 ≤ C) (hdual : DualityWith C) (hm : 2 ≤ m) [NeZero m]
    {ι : Type} [Fintype ι] (M : ι → ι → ZMod m) (hM : ∀ i j, M i j = 0 ↔ i = j)
    (S : Finset ι) (hS : 2 * m ≤ S.card) :
    ∃ a : ZMod m, ∃ T ⊂ S, (S.card : ℝ) ≤
      2 ^ (chargeRate m C * Real.sqrt (logSize (colSpan M a S)) -
        chargeRate m C * Real.sqrt (logSize (colSpan M a T))) * T.card := by
  have hdiag : ∀ i, M i i = 0 := fun i => (hM i i).2 rfl
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hcardpos : ∀ (a : ZMod m) (T : Finset ι), (0 : ℝ) < Nat.card (colSpan M a T) :=
    fun a T => by exact_mod_cast Nat.card_pos
  obtain ⟨a, ha⟩ := exists_biased_frequency M hm hM S hS
  set b := logSize (colSpan M a S) with hb_def
  have hb0 : 0 < b := by
    by_contra hle
    rw [not_lt] at hle
    have hbot := (colSpan_eq_bot_iff M a S).1 (colSpan_eq_bot_of_logSize M a hle)
    have hre : (∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j)).re = (S.card : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        rw [hbot i hi j hj, phase_zero]]
      simp [sq]
    rw [hre] at ha
    have : 0 < (S.card : ℝ) ^ 2 / (2 * m) := by positivity
    have := sq_nonneg (S.card : ℝ)
    rw [neg_div] at ha
    linarith
  have hproper : ∀ T ⊆ S, logSize (colSpan M a T) < b → T ⊂ S := by
    intro T hTS hlt
    refine Finset.ssubset_iff_subset_ne.2 ⟨hTS, ?_⟩
    rintro rfl
    exact lt_irrefl _ hlt
  by_cases hsmall : b ≤ 2 * bits (2 * m)
  · obtain ⟨T, hTS, hcard, hbot⟩ := exists_repeated_columns M a hdiag S
    have hT0 := logSize_colSpan_of_eq_bot M a hbot
    refine ⟨a, T, hproper T hTS (by rw [hT0]; exact hb0), ?_⟩
    rw [hT0]
    refine charge_small hC hm hb0.le hsmall (Nat.cast_nonneg _) ?_
    rw [logSize, rpow_bits (hcardpos a S)]
    exact_mod_cast hcard
  · rw [not_le] at hsmall
    have hbias : (S.card : ℝ) ^ 2 / (2 * m) ≤ ‖∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j)‖ := by
      have h1 := Complex.abs_re_le_norm (∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j))
      have h2 := neg_abs_le (∑ i ∈ S, ∑ j ∈ S, phase m (a * M i j)).re
      rw [neg_div] at ha
      linarith
    have hB1 : 1 ≤ bits (2 * m) := one_le_bits (by linarith)
    obtain ⟨I, hIS, J, hJS, c, hI, hJ, hc⟩ :=
      exists_const_block hdual hm M a S hSne hbias (by linarith)
    set L := (m : ℝ) ^ C * Real.sqrt (b * bits (2 * m)) with hL
    have hcost : ∀ T : Finset ι, (2 : ℝ) ^ (-L) * S.card ≤ 2 * T.card →
        (S.card : ℝ) ≤ 2 ^ (L + 1) * T.card := by
      intro T hT
      have h1 : (2 : ℝ) ^ (L + 1) = 2 ^ L * 2 := by rw [Real.rpow_add two_pos, Real.rpow_one]
      have h2 : (2 : ℝ) ^ L * 2 ^ (-L) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      have hpos : (0 : ℝ) < 2 ^ L := by positivity
      calc (S.card : ℝ) = 2 ^ L * (2 ^ (-L) * S.card) := by rw [← mul_assoc, h2, one_mul]
        _ ≤ 2 ^ L * (2 * T.card) := mul_le_mul_of_nonneg_left hT hpos.le
        _ = 2 ^ (L + 1) * T.card := by rw [h1]; ring
    suffices h : ∃ T ⊆ S, logSize (colSpan M a T) ≤ 3 / 4 * b ∧
        (2 : ℝ) ^ (-L) * S.card ≤ 2 * T.card by
      obtain ⟨T, hTS, hTb, hTcard⟩ := h
      refine ⟨a, T, hproper T hTS (by linarith), ?_⟩
      exact charge_large hC hm hsmall hTb (Nat.cast_nonneg _) (hcost T hTcard)
    have hLpos : (0 : ℝ) < 2 ^ (-L) * S.card := by positivity
    by_cases hcase : min (I.card : ℝ) J.card ≤ 2 * (I ∩ J).card
    · -- The blocks overlap: keep the intersection, where `a • M` vanishes.
      refine ⟨I ∩ J, Finset.inter_subset_left.trans hIS, ?_, ?_⟩
      · have hne : (I ∩ J).Nonempty := by
          rw [← Finset.card_pos]
          have : 0 < min (I.card : ℝ) J.card := lt_min (hLpos.trans_le hI) (hLpos.trans_le hJ)
          exact_mod_cast (by linarith : (0 : ℝ) < (I ∩ J).card)
        obtain ⟨t, ht⟩ := hne
        rw [Finset.mem_inter] at ht
        have hc0 : c = 0 := by rw [← hc t ht.1 t ht.2, hdiag, mul_zero]
        have hbot : colSpan M a (I ∩ J) = ⊥ := by
          rw [colSpan_eq_bot_iff]
          intro i hi j hj
          rw [Finset.mem_inter] at hi hj
          rw [hc i hi.1 j hj.2, hc0]
        rw [logSize_colSpan_of_eq_bot M a hbot]
        linarith
      · exact (le_min hI hJ).trans hcase
    · -- The blocks barely overlap: delete the intersection on both sides.
      rw [not_le] at hcase
      have hI' : (2 : ℝ) ^ (-L) * S.card ≤ 2 * (I \ J).card := by
        have : ((I \ J).card : ℝ) + (I ∩ J).card = I.card := by
          exact_mod_cast Finset.card_sdiff_add_card_inter I J
        have := min_le_left (I.card : ℝ) J.card
        linarith
      have hJ' : (2 : ℝ) ^ (-L) * S.card ≤ 2 * (J \ I).card := by
        have : ((J \ I).card : ℝ) + (J ∩ I).card = J.card := by
          exact_mod_cast Finset.card_sdiff_add_card_inter J I
        rw [Finset.inter_comm] at this
        have := min_le_right (I.card : ℝ) J.card
        linarith
      have hdisj : Disjoint (I \ J) (J \ I) :=
        Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx).2 (Finset.mem_sdiff.1 hx').1
      have hprod := card_mul_card_colSpan_le M a (Finset.sdiff_subset.trans hIS)
        (Finset.sdiff_subset.trans hJS) hdisj c
        (fun i hi j hj => hc i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1)
      have hlog : logSize (colSpan M a (I \ J)) + logSize (colSpan M a (J \ I)) ≤ bits m + b := by
        rw [logSize, logSize, hb_def, logSize,
          ← bits_mul (hcardpos _ _).ne' (hcardpos _ _).ne',
          ← bits_mul (by positivity) (hcardpos _ _).ne']
        apply bits_le_bits (mul_pos (hcardpos _ _) (hcardpos _ _))
        exact_mod_cast hprod
      have hbm : bits m ≤ bits (2 * m) := bits_le_bits (by linarith) (by linarith)
      have h1 := logSize_colSpan_nonneg M a (I \ J)
      have h2 := logSize_colSpan_nonneg M a (J \ I)
      by_cases hle : logSize (colSpan M a (I \ J)) ≤ logSize (colSpan M a (J \ I))
      · exact ⟨I \ J, Finset.sdiff_subset.trans hIS, by linarith, hI'⟩
      · exact ⟨J \ I, Finset.sdiff_subset.trans hJS, by linarith, hJ'⟩

end Charge

/-- **Geometric charging.** Suppose every index set with at least `B` elements has a proper
subset that is smaller by a factor at most `2 ^ (φ a S - φ a T)` for some `a`, where each `φ a`
is monotone and nonnegative. Then every index set has at most `B * 2 ^ ∑ a, φ a S` elements. -/
theorem card_le_of_descent {ι α : Type} [Fintype α] (φ : α → Finset ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hmono : ∀ a (S T : Finset ι), T ⊆ S → φ a T ≤ φ a S) (hnonneg : ∀ a S, 0 ≤ φ a S)
    (hstep : ∀ S : Finset ι, B ≤ S.card →
      ∃ a, ∃ T ⊂ S, (S.card : ℝ) ≤ 2 ^ (φ a S - φ a T) * T.card) (S : Finset ι) :
    (S.card : ℝ) ≤ B * 2 ^ (∑ a, φ a S) := by
  refine Finset.strongInduction (p := fun S => (S.card : ℝ) ≤ B * 2 ^ (∑ a, φ a S))
    (fun S ih => ?_) S
  by_cases hBS : B ≤ S.card
  · obtain ⟨a, T, hTS, hT⟩ := hstep S hBS
    have ihT := ih T hTS
    have hsum : φ a S - φ a T + ∑ a', φ a' T ≤ ∑ a', φ a' S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ (fun a' => φ a' S) (Finset.mem_univ a)]
      have := Finset.sum_le_sum (s := Finset.univ.erase a) fun a' _ => hmono a' S T hTS.subset
      linarith
    calc (S.card : ℝ) ≤ 2 ^ (φ a S - φ a T) * T.card := hT
      _ ≤ 2 ^ (φ a S - φ a T) * (B * 2 ^ (∑ a', φ a' T)) :=
          mul_le_mul_of_nonneg_left ihT (by positivity)
      _ = B * 2 ^ (φ a S - φ a T + ∑ a', φ a' T) := by rw [Real.rpow_add two_pos]; ring
      _ ≤ B * 2 ^ (∑ a', φ a' S) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hsum) hB
  · rw [not_le] at hBS
    calc (S.card : ℝ) ≤ B * 1 := by rw [mul_one]; exact hBS.le
      _ ≤ B * 2 ^ (∑ a, φ a S) := mul_le_mul_of_nonneg_left
          (Real.one_le_rpow one_le_two (Finset.sum_nonneg fun a _ => hnonneg a S)) hB

/-- **The descent bound.** Given the conclusion of `duality` with exponent `C ≥ 0`, a square
matrix over `ZMod m` that vanishes exactly on the diagonal has at most
`2m · 2 ^ (∑ a, K √(log₂ |column span of a • M|))` rows, where `K = chargeRate m C`. -/
theorem card_le_of_zero_diagonal {m : ℕ} [NeZero m] {C : ℝ} (hC : 0 ≤ C)
    (hdual : DualityWith C) (hm : 2 ≤ m) {ι : Type} [Fintype ι] (M : ι → ι → ZMod m)
    (hM : ∀ i j, M i j = 0 ↔ i = j) :
    (Fintype.card ι : ℝ) ≤ 2 * m *
      2 ^ (∑ a : ZMod m, chargeRate m C * Real.sqrt (logSize (colSpan M a Finset.univ))) := by
  have hK : 0 ≤ chargeRate m C := chargeRate_nonneg C
  have key := card_le_of_descent
    (fun a S => chargeRate m C * Real.sqrt (logSize (colSpan M a S))) (2 * m) (by positivity)
    (fun a S T hTS => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (logSize_colSpan_mono M a hTS)) hK)
    (fun a S => mul_nonneg hK (Real.sqrt_nonneg _))
    (fun S hS => descent_step hC hdual hm M hM S (by exact_mod_cast hS))
    Finset.univ
  rwa [Finset.card_univ] at key

/-! ## Matching vector families -/

/-- The column span of `a • (u i · v j)` on all indices has log size at most `d log₂ m`, since
each column is a combination of the `d` coordinate columns of the `u i`. -/
theorem logSize_colSpan_dot_le {ι : Type} [Fintype ι] {m d : ℕ} [NeZero m]
    (u v : ι → Fin d → ZMod m) (a : ZMod m) :
    logSize (colSpan (fun i j => dot (u i) (v j)) a Finset.univ) ≤ d * bits m := by
  let f : (Fin d → ZMod m) →+ (ι → ZMod m) :=
    { toFun := fun y i => a * dot (u i) y
      map_zero' := by funext i; simp [dot]
      map_add' := fun y y' => by funext i; simp [dot, mul_add, Finset.sum_add_distrib] }
  have hle : colSpan (fun i j => dot (u i) (v j)) a Finset.univ ≤ f.range := by
    rw [colSpan, AddSubgroup.closure_le]
    rintro _ ⟨j, -, rfl⟩
    exact AddMonoidHom.mem_range.2 ⟨v j, by funext i; simp [f, column]⟩
  have hcard : Nat.card (colSpan (fun i j => dot (u i) (v j)) a Finset.univ) ≤ m ^ d := by
    calc _ ≤ Nat.card f.range := AddSubgroup.card_le_of_le hle
      _ ≤ Nat.card (Fin d → ZMod m) := by
          refine Nat.card_le_card_of_surjective
            (fun y => (⟨f y, AddMonoidHom.mem_range.2 ⟨y, rfl⟩⟩ : f.range)) ?_
          rintro ⟨_, hx⟩
          obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.1 hx
          exact ⟨y, rfl⟩
      _ = m ^ d := by simp
  rw [logSize]
  calc bits (Nat.card (colSpan (fun i j => dot (u i) (v j)) a Finset.univ))
      ≤ bits ((m : ℝ) ^ d) :=
        bits_le_bits (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hcard)
    _ = d * bits m := bits_pow _ _

/-- **Trivial bound.** The left vectors of a matching family are distinct, so `N ≤ m ^ d`. -/
theorem matching_card_le_pow {m d N : ℕ} [NeZero m] (u v : Fin N → Fin d → ZMod m)
    (huv : ∀ i j, dot (u i) (v j) = 0 ↔ i = j) : N ≤ m ^ d := by
  have hinj : Function.Injective u := by
    intro i j h
    exact (huv i j).1 (by rw [h]; exact (huv j j).2 rfl)
  simpa using Fintype.card_le_of_injective u hinj

/-- **Trivial bound in bits.** A nonempty matching family has log size at most `d log₂ m`. -/
theorem matching_bits_le {m d N : ℕ} [NeZero m] (u v : Fin N → Fin d → ZMod m)
    (huv : ∀ i j, dot (u i) (v j) = 0 ↔ i = j) (hN : 1 ≤ N) : bits N ≤ d * bits m :=
  calc bits N ≤ bits ((m : ℝ) ^ d) :=
        bits_le_bits (by exact_mod_cast hN) (by exact_mod_cast matching_card_le_pow u v huv)
    _ = d * bits m := bits_pow _ _

/-- The final exponent estimate `log₂ (2m) + m K √(d log₂ m) ≤ m ^ (C + 9) √d`. -/
theorem matching_exponent_le {m d : ℕ} {C : ℝ} (hC : 0 ≤ C) (hm : 2 ≤ m) (hd : 1 ≤ d) :
    bits (2 * m) + m * (chargeRate m C * Real.sqrt (d * bits m)) ≤
      (m : ℝ) ^ (C + 9) * Real.sqrt d := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 1 ≤ Real.sqrt d := one_le_sqrt_of_one_le hd1
  have hP : 1 ≤ (m : ℝ) ^ C := Real.one_le_rpow (by linarith) hC
  have hB2 : bits (2 * m) ≤ 2 * m := by
    have := bits_natCast_le (2 * m)
    push_cast at this
    exact this
  have hB2' : 1 ≤ bits (2 * m) := one_le_bits (by linarith)
  have hBm : bits m ≤ m := bits_natCast_le m
  have hBm' : 1 ≤ bits m := one_le_bits hm2
  have hy : Real.sqrt (bits (2 * m)) ≤ 2 * m := (sqrt_le_self_of_one_le hB2').trans hB2
  have hz : Real.sqrt (bits m) ≤ m := (sqrt_le_self_of_one_le hBm').trans hBm
  have hy0 : 0 ≤ Real.sqrt (bits (2 * m)) := Real.sqrt_nonneg _
  have hz0 : 0 ≤ Real.sqrt (bits m) := Real.sqrt_nonneg _
  have hm9 : (m : ℝ) ^ (C + 9) = (m : ℝ) ^ C * (m : ℝ) ^ (9 : ℕ) := by
    rw [Real.rpow_add hm0, ← Real.rpow_natCast]
    norm_num
  have hm6 : (64 : ℝ) ≤ (m : ℝ) ^ (6 : ℕ) := by
    calc (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
      _ ≤ (m : ℝ) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hm2 6
  rw [hm9, chargeRate, Real.sqrt_mul (Nat.cast_nonneg d)]
  have hPmx : 0 ≤ (m : ℝ) ^ C * (m : ℝ) * Real.sqrt d := by positivity
  have hyz : Real.sqrt (bits (2 * m)) * Real.sqrt (bits m) ≤ 2 * m * m :=
    mul_le_mul hy hz hz0 (by positivity)
  have h1 : (m : ℝ) * (16 * ((m : ℝ) ^ C * Real.sqrt (bits (2 * m))) *
      (Real.sqrt d * Real.sqrt (bits m))) ≤ 32 * ((m : ℝ) ^ C * m ^ 3 * Real.sqrt d) := by
    calc (m : ℝ) * (16 * ((m : ℝ) ^ C * Real.sqrt (bits (2 * m))) *
          (Real.sqrt d * Real.sqrt (bits m))) =
          16 * ((m : ℝ) ^ C * m * Real.sqrt d) *
            (Real.sqrt (bits (2 * m)) * Real.sqrt (bits m)) := by ring
      _ ≤ 16 * ((m : ℝ) ^ C * m * Real.sqrt d) * (2 * m * m) :=
          mul_le_mul_of_nonneg_left hyz (by positivity)
      _ = 32 * ((m : ℝ) ^ C * m ^ 3 * Real.sqrt d) := by ring
  have hQ : 1 ≤ (m : ℝ) ^ C * m ^ 2 * Real.sqrt d := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (m : ℝ) ^ C * m ^ 2 * Real.sqrt d := by gcongr
  have h2 : bits (2 * m) ≤ 2 * ((m : ℝ) ^ C * m ^ 3 * Real.sqrt d) := by
    have : (m : ℝ) ^ C * m ^ 3 * Real.sqrt d = m * ((m : ℝ) ^ C * m ^ 2 * Real.sqrt d) := by ring
    rw [this]
    nlinarith
  have h3 : 34 * ((m : ℝ) ^ C * m ^ 3 * Real.sqrt d) ≤
      (m : ℝ) ^ C * (m : ℝ) ^ (9 : ℕ) * Real.sqrt d := by
    have hR : 0 ≤ (m : ℝ) ^ C * m ^ 3 * Real.sqrt d := by positivity
    calc 34 * ((m : ℝ) ^ C * m ^ 3 * Real.sqrt d) ≤
          (m : ℝ) ^ (6 : ℕ) * ((m : ℝ) ^ C * m ^ 3 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_right (by linarith) hR
      _ = (m : ℝ) ^ C * (m : ℝ) ^ (9 : ℕ) * Real.sqrt d := by ring
  linarith

/-- **Theorem 1.3 from Theorem 1.2** (Section 6). Approximate duality implies that every
matching vector family modulo `m ≥ 2` in dimension `d ≥ 1` has size at most `2 ^ (m ^ C √d)`,
with `C` exceeding the duality exponent by `9`. -/
theorem matching_of_duality : duality → matching := by
  intro hdual
  obtain ⟨C, hC, hD⟩ := duality_iff.1 hdual
  refine ⟨C + 9, by linarith, ?_⟩
  intro m d N hm hd u v huv
  have : NeZero m := ⟨by omega⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set M : Fin N → Fin N → ZMod m := fun i j => dot (u i) (v j) with hM_def
  have hK : 0 ≤ chargeRate m C := chargeRate_nonneg C
  have key := card_le_of_zero_diagonal (by linarith) hD hm M huv
  simp only [Fintype.card_fin] at key
  have hΦ : ∑ a : ZMod m, chargeRate m C * Real.sqrt (logSize (colSpan M a Finset.univ)) ≤
      m * (chargeRate m C * Real.sqrt (d * bits m)) := by
    calc _ ≤ ∑ _a : ZMod m, chargeRate m C * Real.sqrt (d * bits m) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (logSize_colSpan_dot_le u v a)) hK
      _ = m * (chargeRate m C * Real.sqrt (d * bits m)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  calc (N : ℝ) ≤ 2 * m * 2 ^ (∑ a : ZMod m,
        chargeRate m C * Real.sqrt (logSize (colSpan M a Finset.univ))) := key
    _ ≤ 2 ^ bits (2 * m) * 2 ^ (m * (chargeRate m C * Real.sqrt (d * bits m))) := by
        rw [rpow_bits (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two hΦ) (by positivity)
    _ = 2 ^ (bits (2 * m) + m * (chargeRate m C * Real.sqrt (d * bits m))) :=
        (Real.rpow_add two_pos _ _).symm
    _ ≤ 2 ^ ((m : ℝ) ^ (C + 9) * Real.sqrt d) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (matching_exponent_le (by linarith) hm hd)

end ApproximateDuality
