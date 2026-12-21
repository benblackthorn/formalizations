module

public import PEMaskTagThin

public section
noncomputable section

/-! # Bounding the number of polynomials with a fixed list of witnesses -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset TagSet

variable {ι K : Type} [Field K] {e : ℕ} {w : ι → Word e → K}

variable [Fintype K]

/-- Repetitions among the second addresses and their translates cost no extra inputs. -/
theorem witness_count (small : TagSmall K) (hw : Function.Injective (Function.uncurry w))
    {i j : ι} (d d' : Word e) (v : K) (k : ℕ)
    (x y : Fin 16 → Word e) (hx : Function.Injective x) (hp : ∀ r t, x r ≠ x t + d)
    (avoid : ∀ r s, (i,x r) ≠ (j,y s) ∧ (i,x r) ≠ (j,y s + d'))
    (P : Finset (Fin 64 → K))
    (hP : ∀ p ∈ P, ∀ r, ratio (tagValue w p) i d (x r) =
      v * (ratio (tagValue w p) j d' (y r)) ^ k) :
    P.card * Fintype.card K ^ 16 ≤ 2 ^ 16 * Fintype.card K ^ 64 := by
  let b := fun r => w j (y r)
  let c := fun r => w j (y r + d')
  refine ratio_count small hw i d x hx hp (univ.image b ∪ univ.image c)
    ((card_union_le _ _).trans (Nat.add_le_add (TagSet.image_card b) (TagSet.image_card c))) ?_
    (fun p r => v * (ratio (tagValue w p) j d' (y r)) ^ k) ?_ P hP
  · intro r h
    rcases mem_union.mp h with h | h
    · obtain ⟨t, _, ht⟩ := mem_image.mp h
      exact (avoid r t).1 (@hw (i, x r) (j, y t) ht.symm)
    · obtain ⟨t, _, ht⟩ := mem_image.mp h
      exact (avoid r t).2 (@hw (i, x r) (j, y t + d') ht.symm)
  · intro p q h
    funext r
    have h₁ := h (b r) (mem_union_left _ (mem_image_of_mem b (mem_univ r)))
    have h₂ := h (c r) (mem_union_right _ (mem_image_of_mem c (mem_univ r)))
    unfold b at h₁
    unfold c at h₂
    rw [ratio, ratio, TagSet.agree h₁, TagSet.agree h₂]

variable {f : ℕ} [Fintype ι]

private theorem degree_size (he : 1000 ≤ e) (hf : 3 * e = 2 * f) : f ≤ 2 ^ (e / 2) := by
  have h := Nat.lt_two_pow_self (n := e / 2 - 2)
  calc
    f ≤ 2 ^ (e / 2 - 2) * 4 := by omega
    _ = 2 ^ (e / 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]

omit [Field K] in
/-- Count both tuples, both tags, both shifts, the scalar and the Frobenius power. -/
theorem witness_size (he : 1000 ≤ e) (hf : 3 * e = 2 * f)
    (hi : Fintype.card ι ≤ 2 ^ (e / 2)) (hq : Fintype.card K = 2 ^ f) :
    Fintype.card ((Fin 16 → Word e) × (Fin 16 → Word e) ×
      ι × ι × Word e × Word e × K × Fin f) * 2 ^ 17 <
      (2 ^ (17 * e / 20 - 13)) ^ 16 * Fintype.card K ^ 16 := by
  simp only [Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, hq]
  have h := degree_size he hf
  calc
    _ ≤ (2 ^ e) ^ 16 * ((2 ^ e) ^ 16 * (2 ^ (e / 2) * (2 ^ (e / 2) *
        (2 ^ e * (2 ^ e * (2 ^ f * 2 ^ (e / 2))))))) * 2 ^ 17 := by gcongr
    _ < _ := by
      simp only [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

end PolylogExtractors.Amplify.Masked

end

/-! ## A single polynomial meets the tests for all pairs, including repeated tags -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset TagSet

variable {ι K : Type} [Fintype ι] [Field K] [Fintype K] {e f : ℕ}
  {w : ι → Word e → K}

private theorem witness_lower {A X : Type} [Fintype X] (S : Finset A)
    (R : X → Prop) (π : X → A) (lift : ∀ a ∈ S, ∃ x, R x ∧ π x = a) :
    S.card ≤ (univ.filter R).card := by
  refine card_le_card_of_surjOn π ?_
  intro a ha
  obtain ⟨x, hx, hπ⟩ := lift a ha
  exact ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩, hπ⟩

private def largeFibres (w : ι → Word e → K) : Finset (Fin 64 → K) :=
  univ.filter fun p => ∃ i d, d ≠ 0 ∧ ∃ z : K,
    30 < (univ.filter fun s => ratio (tagValue w p) i d s = z).card

private theorem fibre_bound (small : TagSmall K) (hf : 3 * e = 2 * f) (he : 100 ≤ e)
    (hi : Fintype.card ι ≤ 2 ^ (e / 2)) (hq : Fintype.card K = 2 ^ f)
    (hw : Function.Injective (Function.uncurry w)) :
    2 * (largeFibres w).card < Fintype.card K ^ 64 := by
  let R := fun (p : Fin 64 → K) (u : (Fin 16 → Word e) × ι × Word e × K) =>
    let (x, i, d, z) := u
    Function.Injective x ∧ (∀ r t, x r ≠ x t + d) ∧
      ∀ r, ratio (tagValue w p) i d (x r) = z
  refine few _ R (1 ^ 16) (fibre_size he hf hi hq) ?_ ?_
  · intro p hp
    obtain ⟨_, i, d, hd, z, hz⟩ := mem_filter.mp hp
    let S := univ.filter fun s => ratio (tagValue w p) i d s = z
    change 30 < S.card at hz
    refine (tuples_card hd S 1 16 (by omega)).trans (witness_lower _ (R p) Prod.fst ?_)
    intro x hx
    obtain ⟨_, h₁, h₂, hm⟩ := mem_filter.mp hx
    exact ⟨(x, i, d, z), ⟨h₁, h₂, fun r => (mem_filter.mp (hm r)).2⟩, rfl⟩
  · rintro ⟨x, i, d, z⟩ P ⟨p, hp⟩ hP
    obtain ⟨h₁, h₂, _⟩ := hP p hp
    exact ratio_count small hw i d x h₁ h₂ ∅ (by simp) (by simp)
      (fun _ _ => z) (fun _ _ _ => rfl) P fun q hq' => (hP q hq').2.2

private def bad (f : ℕ) (w : ι → Word e → K) : Finset (Fin 64 → K) :=
  univ.filter fun p => p ∉ largeFibres w ∧ ¬ Clear f (tagValue w p)

private theorem room_for_tuples (he : 1000 ≤ e) {n : ℕ}
    (large : 2^(17*e/20-2) < 1024*n) :
    2^(17*e/20-13) + 2*16 ≤ n + 2 := by
  have hm : 2^(17*e/20-13) * 2^11 = 2^(17*e/20-2) := by
    rw [← pow_add, show 17*e/20-13+11 = 17*e/20-2 by omega]
  have lo : 2^5 ≤ 2^(17*e/20-13) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem overlap_bound (small : TagSmall K) (hf : 3 * e = 2 * f) (he : 1000 ≤ e)
    (hi : Fintype.card ι ≤ 2 ^ (e / 2)) (hq : Fintype.card K = 2 ^ f)
    (hw : Function.Injective (Function.uncurry w)) :
    2 * (bad f w).card < Fintype.card K ^ 64 := by
  let R := fun (p : Fin 64 → K) (u : (Fin 16 → Word e) × (Fin 16 → Word e) ×
      ι × ι × Word e × Word e × K × Fin f) =>
    let (x, y, i, j, d, t, v, a) := u
    Function.Injective x ∧ (∀ r s, x r ≠ x s + d) ∧
      (∀ r s, (i,x r) ≠ (j,y s) ∧ (i,x r) ≠ (j,y s+t)) ∧
      ∀ r, ratio (tagValue w p) i d (x r) =
        v * (ratio (tagValue w p) j t (y r)) ^ (2 ^ a.val : ℕ)
  refine few _ R _ (witness_size he hf hi hq) ?_ ?_
  · intro p hp
    obtain ⟨_, good, fail⟩ := mem_filter.mp hp
    have fibres : ∀ i d, d ≠ 0 → ∀ z : K,
        (univ.filter fun s => ratio (tagValue w p) i d s = z).card ≤ 30 := by
      intro i d hd z
      exact le_of_not_gt fun hz => good (mem_filter.mpr ⟨mem_univ _, i, d, hd, z, hz⟩)
    have h : ¬ ∀ i j d, d ≠ 0 → ∀ t v, v ≠ 0 → ∀ a : Fin f,
        (overlap (tagValue w p) i j d t v (2 ^ a.val)).card ≤ 2^(17*e/20) :=
      fun hn => fail ⟨nonzero w p, fibres, hn⟩
    push Not at h
    obtain ⟨i, j, d, hd, t, v, _, a, ha⟩ := h
    obtain ⟨u, large⟩ := direct_large hq he hf hd (nonzero w p i) (fibres i d hd) ha
    obtain ⟨S, y, size, eq, avoid⟩ := independent i j d t u (2^a.val) (fibres i d hd)
    refine (tuples_card hd S _ 16 (room_for_tuples he (large.trans_le size))).trans
      (witness_lower _ (R p) Prod.fst ?_)
    intro x hx
    obtain ⟨_, h₁, h₂, hm⟩ := mem_filter.mp hx
    exact ⟨(x, y ∘ x, i, j, d, t, u, a),
      ⟨h₁, h₂, fun r s => avoid _ (hm r) _ (hm s), fun r => eq _ (hm r)⟩, rfl⟩
  · rintro ⟨x, y, i, j, d, t, v, a⟩ P ⟨p, hp⟩ hP
    obtain ⟨h₁, h₂, avoid, _⟩ := hP p hp
    exact witness_count small hw d t v (2 ^ a.val) x y h₁ h₂ avoid P
      fun q hq' => (hP q hq').2.2.2

/-- The table is uniform over all offsets, powers and numbers of data pairs. -/
theorem exists_clear (small : TagSmall K) (hf : 3 * e = 2 * f) (he : 1000 ≤ e)
    (hi : Fintype.card ι ≤ 2 ^ (e / 2)) (hq : Fintype.card K = 2 ^ f)
    (hw : Function.Injective (Function.uncurry w)) :
    ∃ p, Clear f (tagValue w p) := by
  have h₁ := fibre_bound small hf (by omega) hi hq hw
  have h₂ := overlap_bound small hf he hi hq hw
  have h : (largeFibres w ∪ bad f w).card < (univ : Finset (Fin 64 → K)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨p, byContradiction fun fail => hp (mem_union_right _ ?_)⟩
  exact mem_filter.mpr ⟨mem_univ _, fun hf => hp (mem_union_left _ hf), fail⟩

end PolylogExtractors.Amplify.Masked

end

/-! ## Choosing one coefficient vector satisfying the joint tag test -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Tower WordTag

variable {j e : ℕ}

@[expose] def failsPair (j e : ℕ) (n : Fin ((2 ^ deg j) ^ 64)) : Prop :=
  ¬ Clear (deg j) (candidate j e n.val)

/-- Convert the one-based result of the scan to a coefficient index. -/
@[expose] def selectedPair (j e : ℕ) :=
  Folded.Missing.first (failsPair j e) ((2 ^ deg j) ^ 64) - 1

private theorem first_success {m : ℕ} (P : Fin m → Prop) (h : ∃ i, ¬ P i) :
    ∃ i, Folded.Missing.first P m - 1 = i.val ∧ ¬ P i := by
  obtain ⟨i, hi⟩ := h
  have ne : (Folded.Missing.gaps P m).Nonempty :=
    ⟨i, (Folded.Missing.mem _ _ _).mpr ⟨i.isLt, hi⟩⟩
  refine ⟨_, ?_, ((Folded.Missing.mem _ _ _).mp (Finset.min'_mem _ ne)).2⟩
  rw [Folded.Missing.first, dite_eq_left ne, Nat.add_sub_cancel]

theorem selectedPair_success (he : 1000 ≤ e) (hs : 3 * e = 2 * deg j) :
    Clear (deg j) (candidate j e (selectedPair j e)) := by
  have size : 64 ≤ Fintype.card (K j) := by
    rw [Tower.card]
    exact (show 64 ≤ 2 ^ 6 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨p, hp⟩ := exists_clear (tagSmall size) hs he
    (Fintype.card_fin _).le (Tower.card j) (point_injective hs)
  obtain ⟨n, hn⟩ := coeff_onto p
  have ok : ¬ failsPair j e n := not_not.mpr (by rw [candidate, hn]; exact hp)
  obtain ⟨i, eq, hi⟩ := first_success (failsPair j e) ⟨n, ok⟩
  rw [selectedPair, eq]
  exact not_not.mp hi

/-- The first successful table in binary coefficient order. -/
@[expose] def sites (j e : ℕ) : Fin (2 ^ (e / 2)) → Word e → K j :=
  candidate j e (selectedPair j e)

theorem sites_clear (he : 1000 ≤ e) (hs : 3 * e = 2 * deg j) :
    Clear (deg j) (sites j e) :=
  selectedPair_success he hs

end PolylogExtractors.Amplify.Masked

end

/-! ## Testing overlaps with a distinct witnessing point -/

section

namespace PolylogExtractors.Amplify.WordTag

open Classical Tower Finset Program

/-- Count a first address once even if it has many witnesses at the second site. -/
@[expose] def pairBound {l m : ℕ} (c : Fin (2 ^ (m / 2)) → Word m → K l)
    (i k : Fin (2 ^ (m / 2))) (d t : Word m) (v : K l) (a : Fin (deg l)) : Prop :=
  (univ.filter fun s => ∃ y, ¬ (i = k ∧ s = y) ∧
    ratio c i d s = v * ratio c k t y ^ (2 ^ a.val : ℕ)).card ≤ 2 ^ (17 * m / 20)

private theorem pairBound_iff {l m : ℕ} (c : Fin (2 ^ (m / 2)) → Word m → K l)
    (i k : Fin (2 ^ (m / 2))) (d t : Word m) (v : K l) (a : Fin (deg l)) :
    pairBound c i k d t v a ↔
      (Masked.overlap c i k d t v (2 ^ a.val)).card ≤ 2 ^ (17 * m / 20) := by
  unfold pairBound Masked.overlap
  have eq (P : Word m → Prop) (I J : DecidablePred P) :
      @filter _ P I univ = @filter _ P J univ := by rw [Subsingleton.elim I J]
  exact iff_of_eq (congrArg (fun S : Finset (Word m) => S.card ≤ 2 ^ (17 * m / 20)) (eq _ _ _))

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j e n : X → ℕ}
  {i k : (x : X) → Fin (2 ^ (e x / 2))} {s d t : (x : X) → Word (e x)}
  {v : (x : X) → K (j x)} {a : (x : X) → Fin (deg (j x))}

private theorem sameAddress {p q : (x : X) → Word (e x)}
    (u : Program N F (fun x => number (p x))) (w : Program N F (fun x => number (q x))) :
    Program N F (fun x => truth (p x = q x)) := by
  refine (u.chooseEQ w (.const 1) (.const 0)).agree fun x => ?_
  by_cases heq : p x = q x <;> simp [truth, Place.inj.eq_iff, heq]

private theorem has_match (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hk : Small N F (fun x => (k x).val))
    (hd : Program N F (fun x => number (d x))) (ht : Program N F (fun x => number (t x)))
    (hv : Program N F (fun x => encoded (v x))) (ha : Small N F (fun x => (a x).val))
    (hs : Program N F (fun x => number (s x))) :
    Program N F (fun x => truth (∃ y, ¬ (i x = k x ∧ s x = y) ∧
      ratio (candidate (j x) (e x) (n x)) (i x) (d x) (s x) =
        v x * (ratio (candidate (j x) (e x) (n x)) (k x) (t x) y) ^ (2 ^ (a x).val : ℕ))) := by
  let r := fun x => 2 ^ e x
  have power : Small N F (fun x => 2 ^ (a x).val) :=
    ⟨ha.shift, h.size.b.of_le fun x => Nat.pow_le_pow_right (by decide) (a x).isLt.le⟩
  have left := ratio_program (i := i) h hn hi hd hs
  have right := ratio_program (i := fun z : Steps r => k z.1) (h.ix r) (hn.ix r)
    (hk.ix r) (ht.ix r) (address_program h.words)
  have frob := powK (h.field.ix r) right (power.ix r)
  apply someWord h.words
  apply both
  · apply Program.notTest
    apply both
    · exact (sameSite (i := i) (k := k) hi hk).ix r
    · exact sameAddress (p := fun z : Steps r => s z.1) (hs.ix r) (address_program h.words)
  exact sameField (left.ix r) (mulK (h.field.ix r) (hv.ix r) frob)

private theorem overlap_at (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hk : Small N F (fun x => (k x).val))
    (hd : Program N F (fun x => number (d x))) (ht : Program N F (fun x => number (t x)))
    (hv : Program N F (fun x => encoded (v x))) :
    Program N F (fun x => truth (∀ a, pairBound (candidate (j x) (e x) (n x))
      (i x) (k x) (d x) (t x) (v x) a)) := by
  let r := fun x => deg (j x)
  let u := fun z : Steps r => 2 ^ e z.1
  have h' := h.ix r
  have cutoff := (((Small.const 17).mul h'.width).div (.const 20)).shift
  apply forallTest h.field.degree
  unfold pairBound
  refine leTest ?_ cutoff
  apply countWords h'.words
  exact has_match (i := fun z : Steps u => i z.1.1) (k := fun z => k z.1.1) (a := fun z => z.1.2)
    (h'.ix u) ((hn.ix r).ix u) ((hi.ix r).ix u) ((hk.ix r).ix u)
    ((hd.ix r).ix u) ((ht.ix r).ix u) ((hv.ix r).ix u)
    (h.field.degree.index.ix u) (address_program h'.words)

private theorem all_scales (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hk : Small N F (fun x => (k x).val))
    (hd : Program N F (fun x => number (d x))) (ht : Program N F (fun x => number (t x))) :
    Program N F (fun x => truth (∀ v, v ≠ 0 → ∀ a,
      pairBound (candidate (j x) (e x) (n x)) (i x) (k x) (d x) (t x) v a)) := by
  let r := fun x => 2 ^ deg (j x)
  have zero : Program N F (fun x => encoded (0 : K (j x))) :=
    (Program.const 0).agree fun _ => by simp [encoded, number]
  have scalar := scalar_program h.size
  apply allField h.size
  refine unlessTest (sameField scalar (zero.ix r)) ?_
  exact overlap_at (i := fun z : Steps r => i z.1) (k := fun z => k z.1)
    (h.ix r) (hn.ix r) (hi.ix r) (hk.ix r) (hd.ix r) (ht.ix r) scalar

private theorem all_shifts (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hk : Small N F (fun x => (k x).val)) :
    Program N F (fun x => truth (∀ d, d ≠ 0 → ∀ t v, v ≠ 0 → ∀ a,
      pairBound (candidate (j x) (e x) (n x)) (i x) (k x) d t v a)) := by
  let r := fun x => 2 ^ e x
  let u := fun z : Steps r => 2 ^ e z.1
  have h' := h.ix r
  have shift := address_program h.words
  apply allWords h.words
  refine unlessTest (wordZero shift) ?_
  apply allWords h'.words
  exact all_scales (i := fun z : Steps u => i z.1.1) (k := fun z => k z.1.1)
    (h'.ix u) ((hn.ix r).ix u) ((hi.ix r).ix u) ((hk.ix r).ix u)
    (shift.ix u) (address_program h'.words)

/-- Scan ordered pairs of sites, both shifts, scalars and Frobenius powers. -/
theorem masked_overlaps_program (h : Params N F j e) (hn : Program N F n) :
    Program N F (fun x => truth (∀ i k d, d ≠ 0 → ∀ t v, v ≠ 0 → ∀ a,
      (Masked.overlap (candidate (j x) (e x) (n x)) i k d t v (2 ^
        (a : Fin (deg (j x))).val)).card ≤
        2 ^ (17 * e x / 20))) := by
  simp_rw [← pairBound_iff]
  let r := fun x => 2 ^ (e x / 2)
  let u := fun z : Steps r => 2 ^ (e z.1 / 2)
  have h' := h.ix r
  have left := h.sites.index.ix u
  have right := h'.sites.index
  apply forallTest h.sites
  apply forallTest h'.sites
  exact all_shifts (i := fun z : Steps u => z.1.2) (k := fun z => z.2)
    (h'.ix u) ((hn.ix r).ix u) left right

end PolylogExtractors.Amplify.WordTag

end

/-! ## Scanning coefficient vectors with the two numerical tests -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Tower WordTag

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j e n : X → ℕ}

/-- Replacement of zero by one makes the nonvanishing clause automatic. -/
theorem clear_program (h : Params N F j e) (hn : Program N F n) :
    Program N F (fun x => Program.truth
      (Clear (deg (j x)) (candidate (j x) (e x) (n x)))) := by
  have nz : Program N F (fun x => Program.truth
      (∀ i s, candidate (j x) (e x) (n x) i s ≠ 0)) := by
    refine (Program.const 1).agree fun x => ?_
    have ok : ∀ i s, candidate (j x) (e x) (n x) i s ≠ 0 := TagSet.nonzero _ _
    rw [Program.truth, ite_eq_left ok]
  exact both nz (both (fibres_program h hn) (masked_overlaps_program h hn))

/-- The range is polynomial because the number of coefficients is fixed. -/
theorem selectedPair_program (h : Params N F j e) :
    Program N F (fun x => selectedPair (j x) (e x)) := by
  let r := fun x => (2 ^ deg (j x)) ^ 64
  have hr : Small N F r := h.size.power 64
  have test := clear_program (h.ix r) hr.index.p
  have scan := Folded.Missing.program hr (A := fun x => failsPair (j x) (e x)) test.notTest
  exact scan.sub (.const 1)

end PolylogExtractors.Amplify.Masked

end
