module

public import PEMaskTagSplit

public section
noncomputable section

/-! # Separate complex weights from the real weighted estimate -/

section

open Finset

namespace PolylogExtractors.Tagged

/-- Resolve the two weights into their real and imaginary parts. -/
theorem complex_weight {X : Type} [Fintype X] (p q : X → ℝ) (M : X → X → ℝ)
    (u v : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1)
    {b : ℝ} (bound : ∀ U V : X → ℝ, Weight U → Weight V →
      |∑ x, ∑ y, p x * q y * (U x * V y * M x y)| ≤ b) :
    ‖∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y * (M x y : ℂ)‖ ≤ 4*b := by
  let Z := ∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y * (M x y : ℂ)
  let B (U V : X → ℝ) := ∑ x, ∑ y, p x * q y * (U x * V y * M x y)
  let ur (x : X) := (u x).re
  let ui (x : X) := (u x).im
  let vr (x : X) := (v x).re
  let vi (x : X) := (v x).im
  have hur : Weight ur := fun x => (Complex.abs_re_le_norm _).trans (hu x)
  have hui : Weight ui := fun x => (Complex.abs_im_le_norm _).trans (hu x)
  have hvr : Weight vr := fun x => (Complex.abs_re_le_norm _).trans (hv x)
  have hvi : Weight vi := fun x => (Complex.abs_im_le_norm _).trans (hv x)
  have re : Z.re = B ur vr - B ui vi := by
    simp only [Z, B, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [ur, ui, vr, vi, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have im : Z.im = B ur vi + B ui vr := by
    simp only [Z, B, Complex.im_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [ur, ui, vr, vi, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im Z).trans ?_
  rw [re, im, show 4*b = (b+b)+(b+b) by ring]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (bound _ _ hur hvr) (bound _ _ hui hvi)))
    ((abs_add_le _ _).trans (add_le_add (bound _ _ hur hvi) (bound _ _ hui hvr)))

end PolylogExtractors.Tagged

end

/-! ## Complex address masks -/

section

namespace PolylogExtractors.Tagged

open Finset

/-- Apply the real estimate separately to the components of the mask.
Both vanish wherever the original mask does. -/
theorem complex_mask {X A : Type} [Fintype X] (p q : X → ℝ) (a : X → A)
    (P : X → X → ℝ) (M : A → A → ℂ)
    (u v : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1)
    (hM : ∀ x y, ‖M x y‖ ≤ 1)
    {b : ℝ} (bound : ∀ W : A → A → ℝ, (∀ x y, |W x y| ≤ 1) →
      (∀ x y, W x y ≠ 0 → M x y ≠ 0) →
      ∀ U V : X → ℝ, Weight U → Weight V →
      |∑ x, ∑ y, p x * q y * (U x * V y * (W (a x) (a y) * P x y))| ≤ b) :
    ‖∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y * M (a x) (a y) * (P x y : ℂ)‖ ≤
      8*b := by
  let R := fun x y => (M x y).re
  let I := fun x y => (M x y).im
  let Z := fun (W : A → A → ℝ) =>
    ∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y * ((W (a x) (a y) * P x y : ℝ) : ℂ)
  have hr : ‖Z R‖ ≤ 4*b := complex_weight p q _ u v hu hv
    (bound R (fun x y => (Complex.abs_re_le_norm _).trans (hM x y))
      (fun _ _ hn eq => hn (by simp [R, eq])))
  have hi : ‖Z I‖ ≤ 4*b := complex_weight p q _ u v hu hv
    (bound I (fun x y => (Complex.abs_im_le_norm _).trans (hM x y))
      (fun _ _ hn eq => hn (by simp [I, eq])))
  have eq : (∑ x, ∑ y, (p x : ℂ) * (q y : ℂ) * u x * v y *
      M (a x) (a y) * (P x y : ℂ)) = Z R + Z I * Complex.I := by
    simp only [Z, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [R, I, Complex.ofReal_mul]
    conv_lhs => rw [← Complex.re_add_im (M (a x) (a y))]
    ring
  rw [eq, show 8*b = 4*b+4*b by ring]
  refine (norm_add_le _ _).trans (add_le_add hr ?_)
  rwa [norm_mul, Complex.norm_I, mul_one]

end PolylogExtractors.Tagged

end

/-! ## Correlation with repeated tags and a bounded address mask -/

section

namespace PolylogExtractors.Tagged

open Classical Finset Amplify Amplify.Chord Amplify.Masked
local notation "𝔽" => ZMod 2

/-- The support condition survives the split, with no entropy cost for padding. -/
theorem mask_correlation {e f l : ℕ} {K : Type} [Field K] [Algebra 𝔽 K]
    [Fintype K] [CharP K 2] (enc : K ≃ₗ[𝔽] Word f)
    (c : Fin (2^(e/2)) → Word e → K)
    (size : Fintype.card K = 2^f) (sep : Clear f c)
    (he : 10^16 ≤ e) (hf : 3*e = 2*f) (hl : minPairs ≤ l) :
    MaskTagCorrelation l (times enc) (table enc c) := by
  intro h g hg hgh hc i G β p q u v M hβ hp hq hu hv hM safe
  obtain ⟨μ, L, r⟩ := room he hl hg hf
  obtain ⟨j, τ, ht, apart, spare, all, part⟩ :=
    split_mask_sites G hg (by omega) (fun t => idx (i t))
      (by rw [Fintype.card_fin]; exact hc)
  let γ (z : Option (Fin h)) := (β (z.getD (G ⟨0, hg⟩))).comp enc.toLinearMap
  have nz (z) : γ z ≠ 0 := nonzero_form enc (hβ _)
  obtain ⟨ha, hx⟩ := caps enc G j hp r.addr r.cover
  obtain ⟨hb, hy⟩ := caps enc G j hq r.addr r.cover
  have eq := as_pair (l := l) enc c G j part i τ ht β γ (fun _ => rfl)
  let mask := fun (A D : Address (Fin g) e) => M (merge G j A) (merge G j D)
  have on_inputs (x y : TagInput e f l h) :
      M (fun t => (x t).1) (fun t => (y t).1) =
        mask (addresses G j x) (addresses G j y) := by
    unfold mask
    rw [merge_addresses G j all, merge_addresses G j all]
  simp_rw [eq, on_inputs]
  refine (complex_mask p q (addresses G j) _ mask u v hu hv (fun _ _ => hM _ _) ?_).trans
    (mask_loss (L := L) r.addr ?_ ?_)
  · intro W hw supp
    refine masked_pair (a := addresses G j) (x := first enc G) (x' := remaining enc j)
      (ig := fun t => τ (some (G t))) (ib := fun t => τ (j t))
      (β := fun t => γ (some (G t))) (γ := fun t => γ (j t))
      size sep (fun _ => nz _) (fun _ => nz _) hg r hp.1 hq.1 ha hb hx hy W hw ?_
    intro x y hit
    have hn := supp _ _ hit
    rw [← on_inputs] at hn
    exact (safe _ _ hn).trans (Nat.mul_le_mul_left 100
      (singles_le G j i τ ht apart spare x y))
  · have := r.hμ
    omega
  · have := r.small
    have := r.wide
    omega

end PolylogExtractors.Tagged

end

/-! ## Conditional counting at a set of prescribed polynomial inputs -/

section

namespace PolylogExtractors.Amplify

open Classical

/-- Bound joint target matches at sixteen distinct inputs given auxiliary evaluations. -/
@[expose] def TagSmall (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ (a : Fin 16 → K) (aux : Finset K) (T : (Fin 64 → K) → Fin 16 → K),
    Function.Injective a → aux.card ≤ 48 → (∀ i, a i ∉ aux) →
    (∀ p q, (∀ x ∈ aux, tagEval p x = tagEval q x) → T p = T q) →
    (Finset.univ.filter fun p : Fin 64 → K =>
      ∀ i, (if tagEval p (a i) = 0 then 1 else tagEval p (a i)) = T p i).card *
      Fintype.card K ^ 16 ≤ 2 ^ 16 * Fintype.card K ^ 64

end PolylogExtractors.Amplify

end

/-! ## Ordered tuples of disjoint address pairs -/

section

namespace PolylogExtractors.Amplify.TagSet

open Classical Finset

variable {e : ℕ} {d : Word e}

/-- Choose the first endpoint of each pair, in order, from `S`. -/
@[expose] def tuples (d : Word e) (S : Finset (Word e)) (n : ℕ) :
    Finset (Fin n → Word e) :=
  univ.filter fun x => Function.Injective x ∧
    (∀ i j, x i ≠ x j + d) ∧ ∀ i, x i ∈ S

private theorem cons_mem {n : ℕ} {S : Finset (Word e)} {a : Word e} {x : Fin n → Word e}
    (hd : d ≠ 0) (ha : a ∈ S) (hx : x ∈ tuples d ((S.erase a).erase (a + d)) n) :
    (Fin.cons a x : Fin (n + 1) → Word e) ∈ tuples d S (n + 1) := by
  obtain ⟨_, hinj, hpair, hm⟩ := mem_filter.mp hx
  simp only [mem_erase] at hm
  refine mem_filter.mpr ⟨mem_univ _, Fin.cons_injective_of_injective ?_ hinj, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact (hm i).2.1 hi
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    refine ⟨⟨?_, ?_⟩, fun i => ⟨(hm i).1, hpair i⟩⟩
    · exact fun h => hd (add_left_cancel (h.symm.trans (add_zero a).symm))
    · intro j h
      apply (hm j).1
      rw [h, add_assoc, ZModModule.add_self, add_zero]
  · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨ha, fun i => (hm i).2.2⟩

/-- Each earlier choice excludes at most two addresses from the next choice. -/
theorem tuples_card (hd : d ≠ 0) (S : Finset (Word e)) (m n : ℕ)
    (hs : m + 2 * n ≤ S.card + 2) : m ^ n ≤ (tuples d S n).card := by
  induction n generalizing S with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _,
      fun {i} => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    let T := tuples d S (n + 1)
    calc
      m ^ (n + 1) = m * m ^ n := pow_succ' _ _
      _ ≤ S.card * m ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _a ∈ S, m ^ n := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S, (T.filter fun x => x 0 = a).card := by
        refine sum_le_sum fun a ha => ?_
        have h₁ := pred_card_le_card_erase (s := S) (a := a)
        have h₂ := pred_card_le_card_erase (s := S.erase a) (a := a + d)
        refine (ih ((S.erase a).erase (a + d)) (by omega)).trans ?_
        refine card_le_card_of_injOn (fun x => Fin.cons a x) ?_
          (Fin.cons_right_injective (α := fun _ => Word e) a).injOn
        exact fun _ hx => mem_filter.mpr ⟨cons_mem hd ha hx, Fin.cons_zero ..⟩
      _ = (T.filter fun x => x 0 ∈ S).card :=
        sum_card_fiberwise_eq_card_filter T S (fun x => x 0)
      _ ≤ T.card := card_filter_le _ _

end PolylogExtractors.Amplify.TagSet

end

/-! ## Prescribing sixteen ratios with auxiliary evaluations -/

section

namespace PolylogExtractors.Amplify.TagSet

open Classical Finset

variable {ι K : Type} [Field K] {e : ℕ} {w : ι → Word e → K}

theorem nonzero (w : ι → Word e → K) (p : Fin 64 → K) (i : ι) (s : Word e) :
    tagValue w p i s ≠ 0 := by
  unfold tagValue
  split
  · exact one_ne_zero
  · assumption

theorem agree {p q : Fin 64 → K} {i : ι} {s : Word e}
    (h : tagEval p (w i s) = tagEval q (w i s)) :
    tagValue w p i s = tagValue w q i s := by
  simp only [tagValue, h]

omit [Field K] in
theorem image_card (b : Fin 16 → K) : (univ.image b).card ≤ 16 :=
  card_image_le.trans (by rw [card_univ, Fintype.card_fin])

variable [Fintype K]

/-- Expose the denominators along with the evaluations that determine the targets. -/
theorem ratio_count (small : TagSmall K) (hw : Function.Injective (Function.uncurry w))
    (i : ι) (d : Word e) (x : Fin 16 → Word e)
    (hx : Function.Injective x) (hp : ∀ r t, x r ≠ x t + d)
    (B : Finset K) (hB : B.card ≤ 32) (hout : ∀ r, w i (x r) ∉ B)
    (V : (Fin 64 → K) → Fin 16 → K)
    (hV : ∀ p q, (∀ u ∈ B, tagEval p u = tagEval q u) → V p = V q)
    (P : Finset (Fin 64 → K))
    (hP : ∀ p ∈ P, ∀ r, ratio (tagValue w p) i d (x r) = V p r) :
    P.card * Fintype.card K ^ 16 ≤ 2 ^ 16 * Fintype.card K ^ 64 := by
  let b := fun r => w i (x r + d)
  let A := univ.image b ∪ B
  let T := fun p r => V p r * tagValue w p i (x r + d)
  have hi : Function.Injective (w i) := fun {s t} h =>
    congrArg Prod.snd (@hw (i, s) (i, t) h)
  have hA : A.card ≤ 48 :=
    (card_union_le _ _).trans (Nat.add_le_add (image_card b) hB)
  have ha : ∀ r, w i (x r) ∉ A := by
    intro r hr
    rcases mem_union.mp hr with hb | hb
    · obtain ⟨t, _, ht⟩ := mem_image.mp hb
      exact hp r t (hi ht.symm)
    · exact hout r hb
  have hT : ∀ p q, (∀ u ∈ A, tagEval p u = tagEval q u) → T p = T q := by
    intro p q h
    have hv := hV p q fun u hu => h u (mem_union_right _ hu)
    funext r
    exact congrArg₂ (· * ·) (congrFun hv r)
      (agree (h (b r) (mem_union_left _ (mem_image_of_mem b (mem_univ r)))))
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (small (w i ∘ x) A T (hi.comp hx) hA ha hT)
  intro p h
  refine mem_filter.mpr ⟨mem_univ _, fun r => ?_⟩
  exact (div_eq_iff (nonzero w p i (x r + d))).mp (hP p h r)

end PolylogExtractors.Amplify.TagSet

end

/-! ## Double counting the coefficients that fail a tag condition -/

section

namespace PolylogExtractors.Amplify.TagSet

open Classical Finset

/-- Count incidences of bad polynomials with witnesses. The factor two reserves
half the coefficient space for each of the two failure bounds. -/
theorem few {K X : Type} [Field K] [Fintype K] [Fintype X]
    (B : Finset (Fin 64 → K)) (R : (Fin 64 → K) → X → Prop) (L : ℕ)
    (size : Fintype.card X * 2 ^ 17 < L * Fintype.card K ^ 16)
    (many : ∀ p ∈ B, L ≤ (univ.filter (R p)).card)
    (mass : ∀ x, ∀ P : Finset (Fin 64 → K), P.Nonempty → (∀ p ∈ P, R p x) →
      P.card * Fintype.card K ^ 16 ≤ 2 ^ 16 * Fintype.card K ^ 64) :
    2 * B.card < Fintype.card K ^ 64 := by
  let q := Fintype.card K
  have count : B.card * L * q ^ 16 ≤ Fintype.card X * (2 ^ 16 * q ^ 64) := by
    calc
      B.card * L * q ^ 16 = (∑ _p ∈ B, L) * q ^ 16 := by rw [sum_const, smul_eq_mul]
      _ ≤ (∑ p ∈ B, (univ.filter (R p)).card) * q ^ 16 :=
        Nat.mul_le_mul_right _ (sum_le_sum many)
      _ = (∑ x : X, (B.filter fun p => R p x).card) * q ^ 16 := by
        congr 1
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ ≤ ∑ _x : X, 2 ^ 16 * q ^ 64 := by
        rw [sum_mul]
        refine sum_le_sum fun x _ => ?_
        rcases (B.filter fun p => R p x).eq_empty_or_nonempty with h | h
        · rw [h, card_empty, zero_mul]
          exact Nat.zero_le _
        · exact mass x _ h fun _ hp => (mem_filter.mp hp).2
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (L * q ^ 16))
  calc
    2 * B.card * (L * q ^ 16) = 2 * (B.card * L * q ^ 16) := by simp only [mul_assoc]
    _ ≤ 2 * (Fintype.card X * (2 ^ 16 * q ^ 64)) := Nat.mul_le_mul_left _ count
    _ = Fintype.card X * 2 ^ 17 * q ^ 64 := by
      rw [mul_left_comm, ← mul_assoc 2, ← pow_succ', mul_assoc]
    _ < L * q ^ 16 * q ^ 64 := Nat.mul_lt_mul_of_pos_right size
      (pow_pos (Fintype.card_pos (α := K)) _)
    _ = q ^ 64 * (L * q ^ 16) := mul_comm _ _

variable {ι K : Type} [Fintype ι] [Fintype K] {e f : ℕ}

/-- Count the first tuple, tag, shift and prescribed ratio. -/
theorem fibre_size (he : 100 ≤ e) (hf : 3 * e = 2 * f)
    (hi : Fintype.card ι ≤ 2 ^ (e / 2)) (hq : Fintype.card K = 2 ^ f) :
    Fintype.card ((Fin 16 → Word e) × ι × Word e × K) * 2 ^ 17 <
      1 ^ 16 * Fintype.card K ^ 16 := by
  simp only [Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    hq, one_pow, one_mul]
  calc
    _ ≤ (2 ^ e) ^ 16 * (2 ^ (e / 2) * (2 ^ e * 2 ^ f)) * 2 ^ 17 := by gcongr
    _ < _ := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

end PolylogExtractors.Amplify.TagSet

end
