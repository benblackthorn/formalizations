module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import PEExactGridCosts
public import PEGridKernel

public section
noncomputable section

/-! # Transfer from active columns to the bundled row tags -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

local notation "𝔽" => ZMod 2

variable {K J B : Type} [Field K] [Fintype J] [Fintype B] {d f m : ℕ}

/-- Distance is needed only on linear combinations of at most m columns. -/
@[expose] def Spreads (A : J → B → K) (m : ℕ) : Prop :=
  ∀ S : Finset J, S.card ≤ m → ∀ c : J → K, (∃ j ∈ S, c j ≠ 0) →
    Fintype.card B + 1 ≤
      (univ.filter (fun b => ∑ j ∈ S, c j * A j b ≠ 0)).card + m

omit [Fintype J] in
theorem geometric_spreads (m : ℕ) (α : J → K) (β : B → K)
    (ha : Function.Injective α) (hb : Function.Injective β) :
    Spreads (fun j b => entry m (α j) (β b)) m :=
  distance m α β ha hb

variable [Algebra 𝔽 K]

/-- One row of cell words, shifted by a linear combination of its bundle. -/
@[expose] def mixed (A : J → B → K) (enc : K ≃ₗ[𝔽] Word d) (π : Word f →ₗ[𝔽] K)
    (z : J → Word f) (v : B → Word f) : Row J d :=
  fun j => enc (π (z j) + ∑ b, A j b * π (v b))

/-- A nonzero row character supported on at most `m` cells splits into its active
cell tests and at least `card B + 1 - m` nonzero bundle tests. -/
theorem split_character [Fintype K] {A : J → B → K} (hA : Spreads A m)
    (enc : K ≃ₗ[𝔽] Word d) {π : Word f →ₗ[𝔽] K} (hπ : Function.Surjective π)
    {r : Row J d} (hr : r ≠ 0) (hs : (active r).card ≤ m) :
    ∃ (T : Finset B) (δ : J → Word f →ₗ[𝔽] 𝔽) (γ : B → Word f →ₗ[𝔽] 𝔽),
      Fintype.card B + 1 ≤ T.card + m ∧
      (∀ j ∈ active r, δ j ≠ 0) ∧ (∀ b ∈ T, γ b ≠ 0) ∧
      ∀ (z : J → Word f) (v : B → Word f), character r (mixed A enc π z v) =
        (∏ j ∈ active r, sign (δ j (z j) = 0)) * ∏ b ∈ T, sign (γ b (v b) = 0) := by
  obtain ⟨τ,c,ht,hc,hw⟩ := row_scalars enc hr
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  have hi' : i ∈ active r := mem_filter.mpr ⟨mem_univ _, hi⟩
  let u (b : B) := ∑ j ∈ active r, c j * A j b
  let T := univ.filter fun b => u b ≠ 0
  refine ⟨T, fun j => form τ π (c j), fun b => form τ π (u b),
    hA _ hs c ⟨i, hi', hc i hi'⟩,
    fun j hj => form_ne ht hπ (hc j hj), fun b hb => form_ne ht hπ (mem_filter.mp hb).2, ?_⟩
  intro z v
  unfold mixed
  rw [hw, ← sign_sum, ← sign_sum, ← sign_sum]
  change sign _ = sign ((∑ j ∈ active r, τ (c j * π (z j))) = 0) *
    sign ((∑ b ∈ T, τ (u b * π (v b))) = 0)
  rw [show ∀ x y : 𝔽, sign (x = 0) * sign (y = 0) = sign (x+y = 0)
    from fun _ _ => Bit.product _ _]
  have full : (∑ b ∈ T, τ (u b * π (v b))) = ∑ b, τ (u b * π (v b)) := by
    refine sum_subset (subset_univ T) fun b _ hb => ?_
    have hz : u b = 0 := by simpa [T] using hb
    rw [hz, zero_mul, map_zero]
  rw [full]
  simp only [u, mul_add, map_add, mul_sum, sum_mul, map_sum, sum_add_distrib, mul_assoc]
  rw [sum_comm (s := active r) (t := (univ : Finset B))]

end PolylogExtractors.Mosaic

end

/-! ## Site sets on a pair of passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {I J B : Type} {U P Q : Finset I} {m : ℕ}

/-- Cell tags on the left, bundle tags on the right. -/
abbrev Slot (I J B : Type) := Σ _ : I, J ⊕ B

/-- Selected cell and panel slots in each row of `U`. -/
@[expose] def slots (U : Finset I) (A : I → Finset J) (T : I → Finset B) :
    Finset (Slot I J B) :=
  U.sigma fun i => (A i).disjSum (T i)

theorem slots_card (U : Finset I) (A : I → Finset J) (T : I → Finset B) :
    (slots U A T).card = ∑ i ∈ U, ((A i).card + (T i).card) := by
  simp only [slots, card_sigma, card_disjSum]

theorem slots_mono {R : Finset I} {A C : I → Finset J} {T V : I → Finset B}
    (hr : R ⊆ U) (ha : ∀ i, A i ⊆ C i) (ht : ∀ i, T i ⊆ V i) :
    slots R A T ⊆ slots U C V := by
  intro u hu
  obtain ⟨hi,h⟩ := mem_sigma.mp hu
  refine mem_sigma.mpr ⟨hr hi, mem_disjSum.mpr ?_⟩
  rcases mem_disjSum.mp h with ⟨j,hj,r⟩|⟨b,hb,r⟩
  · exact Or.inl ⟨j,ha _ hj,r⟩
  · exact Or.inr ⟨b,ht _ hb,r⟩

theorem half_path [DecidableEq I] (hu : U ⊆ P ∪ Q) :
    ∃ R, (R ⊆ P ∨ R ⊆ Q) ∧ R ⊆ U ∧ R.card = (U.card+1)/2 := by
  have total := card_union_le (U ∩ P) (U ∩ Q)
  rw [← inter_union_distrib_left, inter_eq_left.mpr hu] at total
  rcases le_total (U ∩ P).card (U ∩ Q).card with h|h
  · obtain ⟨R,s,r⟩ := exists_subset_card_eq (show (U.card+1)/2 ≤ (U ∩ Q).card by omega)
    exact ⟨R, Or.inr (s.trans inter_subset_right), s.trans inter_subset_left, r⟩
  obtain ⟨R,s,r⟩ := exists_subset_card_eq (show (U.card+1)/2 ≤ (U ∩ P).card by omega)
  exact ⟨R, Or.inl (s.trans inter_subset_right), s.trans inter_subset_left, r⟩

variable [Fintype B] {T : I → Finset B} {A : I → Finset J}

/-- All the untrimmed bundle tags on R. -/
@[expose] def bundles (J B : Type) [Fintype B] (R : Finset I) : Finset (Slot I J B) :=
  slots R (fun _ => ∅) (fun _ => univ)

private theorem const_sum (U : Finset I) (m : ℕ) : (∑ _ ∈ U, m) = U.card*m := by
  rw [sum_const, smul_eq_mul]

theorem spread_count (lo : ∀ i ∈ U, Fintype.card B ≤ (T i).card + m) (A : I → Finset J) :
    U.card * Fintype.card B ≤ (slots U A T).card + U.card*m := by
  rw [slots_card, ← const_sum U m, ← sum_add_distrib,
    ← const_sum U _]
  exact sum_le_sum fun i hi => (lo i hi).trans (by omega)

theorem controlled [DecidableEq I] (hu : U ⊆ P ∪ Q)
    (size : 100*(m:ℝ) ≤ tagSlack*Fintype.card B)
    (lo : ∀ i ∈ U, Fintype.card B ≤ (T i).card + m) (hi : ∀ i ∈ U, (A i).card ≤ m) :
    let g := ((slots U A T).card + 1)/2
    U.card * Fintype.card B ≤ 3*g ∧
    ∃ R V, (R ⊆ P ∨ R ⊆ Q) ∧ V ⊆ slots U A T ∧ V.card ≤ g ∧
      V ⊆ bundles J B R ∧ (bundles J B R).card ≤ 3*g ∧ 25*((g:ℝ)-V.card) ≤ tagSlack*g := by
  intro g
  obtain ⟨R,path,sub,r⟩ := half_path hu
  let L := slots R (fun _ => (∅ : Finset J)) T
  have upper : (slots U A T).card ≤ U.card * (Fintype.card B + m) := by
    rw [slots_card, ← const_sum U _]
    exact sum_le_sum fun i hi' => by
      rw [add_comm]
      exact Nat.add_le_add (card_le_univ _) (hi i hi')
  have survive : R.card * Fintype.card B ≤ L.card + R.card*m :=
    spread_count (fun i j => lo i (sub j)) _
  obtain ⟨bound,cost⟩ := enough_sites size (spread_count lo A) upper survive r
    (show g = _ from rfl)
  obtain ⟨V,v,card⟩ := exists_subset_card_eq (min_le_right g L.card)
  refine ⟨bound,R,V,path,v.trans (slots_mono sub (fun _ => empty_subset _) (fun _ => Subset.rfl)),
    card.trans_le (min_le_left _ _), v.trans (slots_mono (Subset.refl _) (fun _ => Subset.rfl)
    (fun _ => subset_univ _)), ?_, ?_⟩
  · simp only [bundles, slots_card, card_empty, card_univ, zero_add, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans bound
  rwa [card]

end PolylogExtractors.Mosaic

end

/-! ## Expanding a product of sparse row characters -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

local notation "𝔽" => ZMod 2

variable {I J B K : Type} [Field K] [Algebra 𝔽 K] [Fintype J] [Fintype B]
  {d f m : ℕ} {U : Finset I} {A : J → B → K}

/-- Evaluate every row after the tag values have been supplied. -/
@[expose] def grid (A : J → B → K) (enc : K ≃ₗ[𝔽] Word d)
    (π : Word f →ₗ[𝔽] K) (z : Slot I J B → Word f) (i : I) : Row J d :=
  mixed A enc π (fun j => z ⟨i,.inl j⟩) (fun b => z ⟨i,.inr b⟩)

/-- The same frequencies work on every input. -/
theorem many [Fintype K] (hA : Spreads A m) (enc : K ≃ₗ[𝔽] Word d)
    {π : Word f →ₗ[𝔽] K} (hπ : Function.Surjective π) (r : I → Row J d)
    (hs : ∀ i ∈ U, r i ≠ 0 ∧ (active (r i)).card ≤ m) :
    ∃ (T : I → Finset B) (β : Slot I J B → Word f →ₗ[𝔽] 𝔽),
      (∀ i ∈ U, Fintype.card B ≤ (T i).card + m) ∧
      (∀ v ∈ slots U (fun i => active (r i)) T, β v ≠ 0) ∧
      ∀ z : Slot I J B → Word f, (∏ i ∈ U, character (r i) (grid A enc π z i)) =
        ∏ v ∈ slots U (fun i => active (r i)) T, sign (β v (z v) = 0) := by
  choose! T δ γ lo left right eq using fun i hi =>
    split_character hA enc hπ (hs i hi).1 (hs i hi).2
  refine ⟨T,fun v => Sum.elim (δ v.1) (γ v.1) v.2,
    fun i hi => (Nat.le_succ _).trans (lo i hi), ?_, ?_⟩
  · rintro ⟨i,j|b⟩ hv
    · have hj := mem_sigma.mp hv
      exact left i hj.1 j (inl_mem_disjSum.mp hj.2)
    · have hb := mem_sigma.mp hv
      exact right i hb.1 b (inr_mem_disjSum.mp hb.2)
  intro z
  rw [slots, prod_sigma]
  refine prod_congr rfl fun i hi => ?_
  rw [grid, eq i hi, prod_disjSum]
  rfl

end PolylogExtractors.Mosaic

end

/-! ## The cost of unprescribed coordinates in a row bundle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Boxes

/-- Mass cap for a specified bundle of `k` labels of `w` bits each. -/
@[expose] def bundleBound (k w : ℕ) : ℝ :=
  (2:ℝ)^(-((1-tagSlack/16) * k * w))

theorem bundle_loss {k j g e w : ℕ} (hj : j ≤ k) (hk : k ≤ 3*g)
    (he : e ≤ w) (hs : 25*((g:ℝ)-j) ≤ tagSlack*g) :
    (2:ℝ)^(w*(k-j)) * bundleBound k w ≤ rawBound g e w := by
  unfold rawBound tagError bundleBound
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2), Nat.cast_mul, Nat.cast_sub hj]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hτ : 0 ≤ tagSlack := by unfold tagSlack; positivity
  have h1 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg w)
  have h2 := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ 3*g by exact_mod_cast hk)
    (mul_nonneg hτ (Nat.cast_nonneg w))
  have h3 := mul_le_mul_of_nonneg_left (show (e:ℝ) ≤ w by exact_mod_cast he)
    (mul_nonneg hτ (Nat.cast_nonneg g))
  linarith only [h1, h2, h3, mul_nonneg (mul_nonneg hτ (Nat.cast_nonneg g)) (Nat.cast_nonneg w)]

variable {X κ V : Type} {p : X → ℝ} {S : Finset X}
  {K J : Finset κ} {g e w : ℕ}

/-- A cap on the empirical fiber of the whole bundle, indexed by the
set of sites K. Empty fibers never need to be considered. -/
@[expose] def Bundle [DecidableEq V] (p : X → ℝ) (S : Finset X) (K : Finset κ)
    (v : X → κ → V) (w : ℕ) : Prop :=
  ∀ x, wt p (S.filter fun y => ∀ i ∈ K, v y i = v x i) ≤ bundleBound K.card w

/-- Retaining the values on J costs at most one alphabet factor per
coordinate of the complement. The prescribed values can include extra
sites outside K. -/
theorem Bundle.restrictSites [Fintype V] [DecidableEq V] {v : X → κ → V} (cap : Bundle p S K v w)
    (hp : ∀ x, 0 ≤ p x) (hv : Fintype.card V = 2^w) (i : Fin g → κ)
    (sub : J ⊆ K) (covered : ∀ j ∈ J, ∃ u, i u = j) (hk : K.card ≤ 3*g)
    (he : e ≤ w) (hs : 25*((g:ℝ)-J.card) ≤ tagSlack*g) (z : Fin g → V) :
    wt p (S.filter fun x => (fun u => v x (i u)) = z) ≤ rawBound g e w := by
  let A := S.filter fun x => (fun u => v x (i u)) = z
  let R (x : X) : ↥(K \ J) → V := fun j => v x j.val
  have step (u : ↥(K \ J) → V) : wt p (A.filter fun x => R x = u) ≤ bundleBound K.card w := by
    rcases (A.filter fun x => R x = u).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · rw [h, wt, sum_empty]
      unfold bundleBound
      positivity
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    refine (up hp ?_).trans (cap x)
    intro y hy
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨(mem_filter.mp hy).1, fun j hj => ?_⟩
    by_cases a : j ∈ J
    · obtain ⟨b,rfl⟩ := covered j a
      exact congrFun ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm) b
    exact congrFun (ey.trans ex.symm) ⟨j,mem_sdiff.mpr ⟨hj,a⟩⟩
  change wt p A ≤ _
  rw [wt, ← sum_fiberwise A R]
  refine (sum_le_sum (fun u _ => step u)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_coe, hv,
    card_sdiff_of_subset sub, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact bundle_loss (card_le_card sub) hk he hs

end PolylogExtractors.Mosaic

end

/-! ## From bundle caps to the half-site bound -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {κ X Y : Type} {e f l g : ℕ} {J K H : Finset κ}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset X} {T : Finset Y}

/-- An address of `e` bits and `l` pairs of `f`-bit data words. -/
abbrev Site (e f l : ℕ) := Word e × TagData f l

/-- An address cap and a data cap on exactly the same bundles. -/
@[expose] def BundleCaps (p : X → ℝ) (S : Finset X) (K : Finset κ)
    (z : X → κ → Site e f l) : Prop :=
  Bundle p S K (fun x i => (z x i).1) e ∧
  Bundle p S K (fun x i => (z x i).2) (2*f*l)

private theorem extend_sites (hj : J ⊆ H) (hc : J.card ≤ g) (hg : g ≤ H.card) :
    ∃ G : Fin g ↪ Fin H.card, ∀ j ∈ J, ∃ u, (H.equivFin.symm (G u)).val = j := by
  obtain ⟨L,hJL,hLH,size⟩ := exists_subsuperset_card_eq hj hc hg
  let e := (Finset.equivFinOfCardEq size).symm
  let a : L → H := fun j => ⟨j.val,hLH j.property⟩
  have inj : Function.Injective a := fun _ _ h => Subtype.ext (congrArg (fun z : H => z.val) h)
  refine ⟨⟨fun i => H.equivFin (a (e i)), H.equivFin.injective.comp (inj.comp e.injective)⟩,
    fun j h => ⟨e.symm ⟨j,hJL h⟩, ?_⟩⟩
  simp [a]

private theorem num_data (f l : ℕ) : Fintype.card (TagData f l) = 2^(2*f*l) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, TV.card,
    ← pow_add, ← pow_mul, two_mul]

theorem BundleCaps.raw {z : X → κ → Site e f l} (b : BundleCaps p S K z)
    (hp : ∀ x, 0 ≤ p x) (h : J ⊆ K) (hk : K.card ≤ 3*g)
    (he : e ≤ 2*f*l) (hs : 25*((g:ℝ)-J.card) ≤ tagSlack*g)
    {G : Fin g ↪ Fin H.card} (covered : ∀ j ∈ J, ∃ u, (H.equivFin.symm (G u)).val = j) :
    RawCaps p S G (fun x u => z x (H.equivFin.symm u).val) :=
  ⟨b.1.restrictSites hp (TV.card e) (fun u => (H.equivFin.symm (G u)).val) h covered hk le_rfl hs,
    b.2.restrictSites hp (num_data f l) (fun u => (H.equivFin.symm (G u)).val) h covered hk he hs⟩

/-- A set of tags can be tested as soon as its intersection with
one controlled bundle set contains almost half as many tags. -/
theorem sites [Fintype X] [Fintype Y] {mul : Word f → Word f → Word f}
    {c : Word (e/2) → Word e → Word f} (hc : TagCorrelation l mul c)
    (hg : 1 ≤ g) (half : g = (H.card+1)/2) (hw : 2*g ≤ 2^(e/2))
    (sub : J ⊆ H) (hj : J.card ≤ g) (h : J ⊆ K) (hk : K.card ≤ 3*g)
    (he : e ≤ 2*f*l) (hs : 25*((g:ℝ)-J.card) ≤ tagSlack*g)
    (tag : κ ↪ Word (e/2)) (β : κ → Word f →ₗ[ZMod 2] ZMod 2) (hb : ∀ j ∈ H, β j ≠ 0)
    (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (hp : Source p 0) (hq : Source q 0) (ha : BundleCaps p S K a) (hd : BundleCaps q T K b) :
    |onBox p q (S,T) (fun x y =>
      ∏ j ∈ H, sign (β j (taggedProduct mul c (tag j) (a x j + b y j)) = 0))| ≤ tagError g e := by
  obtain ⟨G,cover⟩ := extend_sites sub hj (by omega)
  let ι : Fin H.card ↪ Word (e/2) := ⟨fun u => tag (H.equivFin.symm u).val,
    tag.injective.comp (Subtype.val_injective.comp H.equivFin.symm.injective)⟩
  have corr := tag_box hc hg half hw ι G (fun u => β (H.equivFin.symm u).val)
    (fun u => hb _ (H.equivFin.symm u).property) _ _ hp hq
    (ha.raw hp.1 h hk he hs cover) (hd.raw hq.1 h hk he hs cover)
  refine le_trans (le_of_eq (congrArg abs (congrArg (onBox p q (S,T)) ?_))) corr
  funext x y
  rw [← prod_coe_sort H, ← H.equivFin.symm.prod_comp]
  rfl

end PolylogExtractors.Mosaic

end
