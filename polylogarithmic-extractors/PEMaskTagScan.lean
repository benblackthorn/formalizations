module

public import Mathlib.Algebra.Polynomial.Roots
public import PEFoldedEnumeration

public section
noncomputable section

/-! # Bounded tests over words and field elements -/

section

namespace PolylogExtractors.Amplify.WordTag

open Classical Tower Program Folded.Missing

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {e j r t : X → ℕ}
  {P Q : X → Prop}

theorem both (a : Program N F (fun x => truth (P x))) (b : Program N F (fun x => truth (Q x))) :
    Program N F (fun x => truth (P x ∧ Q x)) :=
  (a.mul b).agree fun x => by by_cases hp : P x <;> simp [truth, hp]

/-- A true exception exempts this case from the bound. -/
theorem unlessTest (a : Program N F (fun x => truth (P x)))
    (b : Program N F (fun x => truth (Q x))) :
    Program N F (fun x => truth (¬ P x → Q x)) :=
  (a.chooseEQ (.const 1) (.const 1) b).agree fun x => by
    by_cases hp : P x <;> simp [truth, hp]

theorem leTest (a : Program N F r) (b : Program N F t) :
    Program N F (fun x => truth (r x ≤ t x)) :=
  (a.chooseLE b (.const 1) (.const 0)).agree fun x => by
    by_cases h : r x ≤ t x <;> simp [truth, h]

theorem sameSite {i k : (x : X) → Fin (r x)}
    (a : Small N F (fun x => (i x).val)) (b : Small N F (fun x => (k x).val)) :
    Program N F (fun x => truth (i x = k x)) := by
  refine (a.p.chooseEQ b.p (.const 1) (.const 0)).agree fun x => ?_
  by_cases h : i x = k x <;> simp [truth, ← Fin.ext_iff, h]

theorem sameField {u v : (x : X) → K (j x)}
    (a : Program N F (fun x => encoded (u x))) (b : Program N F (fun x => encoded (v x))) :
    Program N F (fun x => truth (u x = v x)) := by
  refine (a.chooseEQ b (.const 1) (.const 0)).agree fun x => ?_
  by_cases h : u x = v x <;> simp [truth, encoded_inj.eq_iff, h]

variable {A : (x : X) → Word (e x) → Prop}

theorem address_program (h : Small N F (fun x => 2 ^ e x)) :
    Program (fun z : Steps (fun x => 2 ^ e x) => N z.1) (indexed F _)
      (fun z => number (root (e := e z.1) z.2)) :=
  h.index.p.agree fun _ => (root_number _).symm

theorem allWords (h : Small N F (fun x => 2 ^ e x))
    (a : Program (fun z : Steps (fun x => 2 ^ e x) => N z.1) (indexed F _)
      (fun z => truth (A z.1 (root z.2)))) :
    Program N F (fun x => truth (∀ s, A x s)) := by
  have p := forallTest h (p := fun x i => A x (root i)) a
  exact p.agree fun x => congrArg truth (propext (root_onto.forall (p := A x)).symm)

theorem someWord (h : Small N F (fun x => 2 ^ e x))
    (a : Program (fun z : Steps (fun x => 2 ^ e x) => N z.1) (indexed F _)
      (fun z => truth (A z.1 (root z.2)))) :
    Program N F (fun x => truth (∃ s, A x s)) := by
  have p := existsTest h (p := fun x i => A x (root i)) a
  exact p.agree fun x => congrArg truth (propext (root_onto.exists (p := A x)).symm)

private theorem count_eq {m : ℕ} (B : Word m → Prop) [DecidablePred B] :
    (∑ i : Fin (2 ^ m), truth (B (root i))) = (Finset.univ.filter B).card := by
  let E : Fin (2 ^ m) ≃ Word m :=
    ⟨root, fun s => ⟨number s, Place.number_bound s⟩, fun i => Fin.ext (root_number i),
      fun s => Place.word_number s⟩
  refine (Equiv.sum_comp E (fun s => truth (B s))).trans ?_
  have step (s : Word m) : truth (B s) = if B s then 1 else 0 := by
    by_cases hs : B s <;> simp [truth, hs]
  simp only [step, Finset.sum_boole, Nat.cast_id]

theorem countWords (h : Small N F (fun x => 2 ^ e x))
    [∀ x, DecidablePred (A x)]
    (a : Program (fun z : Steps (fun x => 2 ^ e x) => N z.1) (indexed F _)
      (fun z => truth (A z.1 (root z.2)))) :
    Program N F (fun x => (Finset.univ.filter (A x)).card) :=
  (finSum h (q := fun x i => truth (A x (root i))) a).agree fun x => count_eq (A x)

private theorem decode_onto (l : ℕ) :
    Function.Surjective (fun i : Fin (2 ^ deg l) => decode l i.val) :=
  fun v => ⟨⟨encoded v, repr_bound v⟩, decode_encoded v⟩

theorem allField (h : Small N F (fun x => 2 ^ deg (j x)))
    {B : (x : X) → K (j x) → Prop}
    (a : Program (fun z : Steps (fun x => 2 ^ deg (j x)) => N z.1) (indexed F _)
      (fun z => truth (B z.1 (decode (j z.1) z.2.val)))) :
    Program N F (fun x => truth (∀ v, B x v)) := by
  have p := forallTest h (p := fun x i => B x (decode (j x) i.val)) a
  exact p.agree fun x => congrArg truth (propext ((decode_onto _).forall (p := B x)).symm)

theorem scalar_program (h : Small N F (fun x => 2 ^ deg (j x))) :
    Program (fun z : Steps (fun x => 2 ^ deg (j x)) => N z.1) (indexed F _)
      (fun z => encoded (decode (j z.1) z.2.val)) :=
  h.index.p.agree fun z => ((encoded_decode _ _).trans (Nat.mod_eq_of_lt z.2.isLt)).symm

end PolylogExtractors.Amplify.WordTag

end

/-! ## Testing the multiplicity of each ratio -/

section

namespace PolylogExtractors.Amplify.WordTag

open Classical Tower Finset Program

variable {X : Type} {N : X → ℕ} {F : X → ℕ → ℕ} {j e n : X → ℕ}
  {i : (x : X) → Fin (2 ^ (e x / 2))} {d : (x : X) → Word (e x)}

private theorem fibres_at (h : Params N F j e) (hn : Program N F n)
    (hi : Small N F (fun x => (i x).val)) (hd : Program N F (fun x => number (d x))) :
    Program N F (fun x => truth (∀ z : K (j x),
      (univ.filter fun s =>
        ratio (candidate (j x) (e x) (n x)) (i x) (d x) s = z).card ≤ 30)) := by
  let r := fun x => 2 ^ deg (j x)
  let t := fun z : Steps r => 2 ^ e z.1
  have h' := h.ix r
  apply allField h.size
  refine leTest ?_ (.const 30)
  apply countWords h'.words
  have p := ratio_program (i := fun z : Steps t => i z.1.1)
    (h'.ix t) ((hn.ix r).ix t) ((hi.ix r).ix t) ((hd.ix r).ix t) (address_program h'.words)
  exact sameField p ((scalar_program h.size).ix t)

/-- Scan all sites and nonzero shifts. Count addresses in every field fibre. -/
theorem fibres_program (h : Params N F j e) (hn : Program N F n) :
    Program N F (fun x => truth (∀ i d, d ≠ 0 → ∀ z : K (j x),
      (univ.filter fun s =>
        ratio (candidate (j x) (e x) (n x)) i d s = z).card ≤ 30)) := by
  let r := fun x => 2 ^ (e x / 2)
  let t := fun z : Steps r => 2 ^ e z.1
  have h' := h.ix r
  apply forallTest h.sites
  apply allWords h'.words
  have d := address_program h'.words
  refine unlessTest (wordZero d) ?_
  exact fibres_at (i := fun z : Steps t => z.1.2)
    (h'.ix t) ((hn.ix r).ix t) (h.sites.index.ix t) d

end PolylogExtractors.Amplify.WordTag

end

/-! ## The two uniform programs at scale 2^e -/

section

namespace PolylogExtractors.Tagged

open Amplify Tower

theorem params {X : Type} (s : X → Size) (a b : X → ℕ) :
    WordTag.Params (fun x => 2^(s x).val) (fun x => registers [(s x).val, a x, b x])
      (fun x => index (s x)) (fun x => (s x).val) := by
  let n := fun x => 2^(s x).val
  let v := fun x => registers [(s x).val, a x, b x]
  have hn := Bounded.self n
  have width : Small n v (fun x => (s x).val) :=
    Small.reg 0 (fun _ => rfl) (hn.of_le fun _ => Nat.lt_two_pow_self.le)
  have field : Small n v (fun x => q (index (s x))) := by
    refine ((((Small.const 3).mul width).div (.const 2)).div (.const 2)).agree fun x => ?_
    rw [degree, deg, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨width, field, ⟨field.degree.shift, (hn.mul hn).of_le ?_⟩, fun x => shape (s x)⟩
  intro x
  unfold n
  rw [← pow_add]
  have := shape (s x)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Admissible address width paired with two corresponding field words for multiplication. -/
abbrev MulInput := (e : Size) × Word (3*e.val/2) × Word (3*e.val/2)
/-- Admissible width, site tag and address for computing a field coefficient. -/
abbrev CoeffInput := (e : Size) × Word (e.val/2) × Word e.val

theorem mul_program :
    Program (fun z : MulInput => 2^z.1.val)
      (fun z => registers [z.1.val,number z.2.1,number z.2.2])
      (fun z => number (mul z.1 z.2.1 z.2.2)) := by
  have h := params (fun z : MulInput => z.1) (fun z => number z.2.1) (fun z => number z.2.2)
  have b := ((Small.const 3).mul h.width).div (.const 2)
  simp only [mul, times, number_coordinates]
  refine Program.mulK (j := fun z : MulInput => index z.1) (a := fun z : MulInput =>
    (coordinates z.1).symm z.2.1)
    (b := fun z => (coordinates z.1).symm z.2.2) h.field ?_ ?_
  · exact (Program.reg 1 (fun _ => rfl) (b.b.word (fun z => z.2.1))).agree
      (fun z => (encoded_inverse z.1 _).symm)
  · exact (Program.reg 2 (fun _ => rfl) (b.b.word (fun z => z.2.2))).agree
      (fun z => (encoded_inverse z.1 _).symm)

end PolylogExtractors.Tagged

end

/-! ## Witnesses traversing the first address pair backwards -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset Polynomial

variable {ι K : Type} [Field K] {e f : ℕ}

theorem ratio_flip (c : ι → Word e → K) (i : ι) (d s : Word e) :
    ratio c i d (s+d) = (ratio c i d s)⁻¹ := by
  rw [ratio, add_assoc, ZModModule.add_self, add_zero, ratio, inv_div]

/-- Either the given Frobenius power or its inverse has small degree. -/
private theorem short_power [Fintype K] (hq : Fintype.card K = 2^f) (a : Fin f) (v : K) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2^(f/2)+1 ∧ ∃ w : K, ∀ z : K, z^(2^a.val+1 : ℕ) = v → z^n = w := by
  by_cases h : a.val ≤ f/2
  · exact ⟨_, Nat.succ_pos _, Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) h),
      v, fun _ eq => eq⟩
  refine ⟨2^(f-a.val)+1, Nat.succ_pos _,
    Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (by omega)), v^(2^(f-a.val) : ℕ), ?_⟩
  intro z eq
  rw [← eq, pow_succ z (2^a.val), mul_pow, ← pow_mul, ← pow_add (2:ℕ),
    Nat.add_sub_of_le a.isLt.le, ← hq, FiniteField.pow_card, pow_succ, mul_comm]

theorem reversing_bound [Fintype K] (hq : Fintype.card K = 2^f)
    (r : Word e → K) (hr : ∀ z, (univ.filter fun s => r s = z).card ≤ 30)
    (a : Fin f) (v : K) :
    (univ.filter fun s => r s ^ (2^a.val+1 : ℕ) = v).card ≤ 30 * (2^(f/2)+1) := by
  let S := univ.filter fun s => r s ^ (2^a.val+1 : ℕ) = v
  obtain ⟨n, hn, size, w, root⟩ := short_power hq a v
  have sub : S.image r ⊆ nthRootsFinset n w := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact (mem_nthRootsFinset hn w).mpr (root _ (mem_filter.mp hs).2)
  have lim : (nthRootsFinset n w).card ≤ n := by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots n w)
  have upper : S.card ≤ 30 * (S.image r).card :=
    card_le_mul_card_image S 30 fun z _ =>
      (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hr z)
  exact upper.trans (Nat.mul_le_mul_left 30 ((card_le_card sub).trans (lim.trans size)))

end PolylogExtractors.Amplify.Masked

end

/-! ## Orienting each match to expose a fresh numerator -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset

variable {ι K : Type} [Field K] {e f : ℕ}

/-- Neither point of the second ratio equals the numerator of the first. -/
@[expose] def direct (c : ι → Word e → K) (i j : ι)
    (d t : Word e) (v : K) (k : ℕ) : Finset (Word e) :=
  univ.filter fun s => ∃ y, ¬ (i = j ∧ s = y) ∧ ¬ (i = j ∧ s = y+t) ∧
    ratio c i d s = v * ratio c j t y ^ k

private theorem orient (c : ι → Word e → K) (i j : ι)
    (d t : Word e) (v : K) (k : ℕ)
    (hd : d ≠ 0) (nz : ∀ s, c i s ≠ 0) :
    overlap c i j d t v k ⊆ direct c i j d t v k ∪
      (direct c i j d t v⁻¹ k).image (· + d) ∪
      univ.filter fun s => ratio c i d s ^ (k+1) = v := by
  intro s hs
  obtain ⟨_, y, hy, eq⟩ := mem_filter.mp hs
  by_cases h : i = j ∧ s = y + t
  · obtain ⟨hij, hs'⟩ := h
    subst j
    subst s
    by_cases h' : y+t+d = y
    · have htd : t = d := by
        have h₁ := congrArg (· + d) h'
        rw [add_assoc, ZModModule.add_self, add_zero] at h₁
        exact add_left_cancel h₁
      subst t
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      have rev : ratio c i d y = (ratio c i d (y+d))⁻¹ := by
        rw [ratio_flip, inv_inv]
      rw [rev, inv_pow, ← div_eq_mul_inv] at eq
      have hn : ratio c i d (y+d) ≠ 0 := div_ne_zero (nz _) (nz _)
      rw [pow_succ', (eq_div_iff (pow_ne_zero _ hn)).mp eq]
    refine mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨y+t+d, mem_filter.mpr ⟨mem_univ _, y+t, ?_, ?_, ?_⟩, ?_⟩))
    · intro ht
      exact hd (add_left_cancel (ht.2.trans (add_zero _).symm))
    · intro ht
      exact h' (ht.2.trans (by rw [add_assoc, ZModModule.add_self, add_zero]))
    · rw [ratio_flip c i d (y+t), ratio_flip c i t y, eq, mul_inv, inv_pow]
    · rw [add_assoc, ZModModule.add_self, add_zero]
  exact mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨mem_univ _, y, hy, h, eq⟩))

private theorem orientation_room (he : 1000 ≤ e) (hf : 3 * e = 2 * f) :
    2^(17*e/20-2) + 2^(17*e/20-2) + 30 * (2^(f/2)+1) ≤ 2^(17*e/20) := by
  have h₁ : 2^(f/2) * 2^7 ≤ 2^(17*e/20) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(17*e/20-2) * 2^2 = 2^(17*e/20) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hp : 0 < (2:ℕ)^(f/2) := by positivity
  omega

/-- A violating overlap contains a large group oriented the same way. -/
theorem direct_large [Fintype K] (hq : Fintype.card K = 2^f)
    (he : 1000 ≤ e) (hf : 3 * e = 2 * f)
    {c : ι → Word e → K} {i j : ι} {d t : Word e} {v : K} {a : Fin f}
    (hd : d ≠ 0) (nz : ∀ s, c i s ≠ 0)
    (fib : ∀ z, (univ.filter fun s => ratio c i d s = z).card ≤ 30)
    (large : 2^(17*e/20) < (overlap c i j d t v (2^a.val)).card) :
    ∃ u : K, 2^(17*e/20-2) < (direct c i j d t u (2^a.val)).card := by
  by_contra! bounded
  have bound := (card_le_card (orient c i j d t v (2^a.val) hd nz)).trans
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (bounded v) (card_image_le.trans (bounded v⁻¹))))
      (reversing_bound hq _ fib a v)))
  exact large.not_ge (bound.trans (orientation_room he hf))

end PolylogExtractors.Amplify.Masked

end

/-! ## Selecting ratios whose numerators avoid all second endpoints -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset

/-- Remove both directions of conflict at each choice. -/
private theorem thin {A B : Type} [DecidableEq B] (S : Finset A)
    (f g : A → B) (hf : Function.Injective f)
    (avoid : ∀ i ∈ S, f i ≠ g i)
    (small : ∀ b, (S.filter fun i => g i = b).card ≤ 30) :
    ∃ T ⊆ S, S.card ≤ 32*T.card ∧ ∀ i ∈ T, ∀ j ∈ T, f i ≠ g j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨∅, empty_subset _, by simp [h], by simp⟩
    let D := S.filter fun i => g i = f a
    let E := S.filter fun i => f i = g a
    let R := insert a (D ∪ E)
    have sub : R ⊆ S := insert_subset ha (union_subset (filter_subset _ _) (filter_subset _ _))
    have ar : a ∈ R := mem_insert_self _ _
    have card : R.card ≤ 32 := by
      have hE : E.card ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
        hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      have hD : D.card ≤ 30 := small _
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add hD hE)) 1)
    have hs : S \ R ⊆ S := sdiff_subset
    obtain ⟨T, ht, nt, ok⟩ := ih (S \ R) (sdiff_ssubset sub ⟨a, ar⟩)
      (fun i hi => avoid i (hs hi))
      (fun b => (card_le_card (filter_subset_filter _ hs)).trans (small b))
    have live : T ⊆ S := ht.trans hs
    refine ⟨insert a T, insert_subset ha live, ?_, ?_⟩
    · have hn : a ∉ T := fun h => (mem_sdiff.mp (ht h)).2 ar
      rw [card_insert_of_notMem hn]
      have total := card_sdiff_add_card_eq_card sub
      omega
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl | ri <;> rcases mem_insert.mp hj with rfl | rj
      · exact avoid _ ha
      · intro eq
        exact (mem_sdiff.mp (ht rj)).2 (mem_insert_of_mem
          (mem_union_left _ (mem_filter.mpr ⟨live rj, eq.symm⟩)))
      · intro eq
        exact (mem_sdiff.mp (ht ri)).2 (mem_insert_of_mem
          (mem_union_right _ (mem_filter.mpr ⟨live ri, eq⟩)))
      · exact ok _ ri _ rj

variable {ι K : Type} [Field K] {e : ℕ}

/-- One thinning for each endpoint costs a factor of at most 1024. -/
theorem independent {c : ι → Word e → K}
    (i j : ι) (d t : Word e) (v : K) (k : ℕ)
    (fib : ∀ z, (univ.filter fun s => ratio c i d s = z).card ≤ 30) :
    ∃ (S : Finset (Word e)) (y : Word e → Word e),
      (direct c i j d t v k).card ≤ 1024*S.card ∧
      (∀ x ∈ S, ratio c i d x = v * ratio c j t (y x) ^ k) ∧
      ∀ x ∈ S, ∀ z ∈ S, (i,x) ≠ (j,y z) ∧ (i,x) ≠ (j,y z+t) := by
  let A := direct c i j d t v k
  choose! y h₁ h₂ eq using fun s (hs : s ∈ A) => (mem_filter.mp hs).2
  have inj : Function.Injective (fun x : Word e => (i,x)) :=
    fun _ _ h => congrArg Prod.snd h
  have first (s) (hs : s ∈ A) : (i,s) ≠ (j,y s) := fun h =>
    h₁ s hs (Prod.mk.inj h)
  have second (s) (hs : s ∈ A) : (i,s) ≠ (j,y s+t) := fun h =>
    h₂ s hs (Prod.mk.inj h)
  obtain ⟨U, sub, size, hu⟩ := thin A _ (fun s => (j,y s)) inj first
    (fun b => (card_le_card (show (A.filter fun s => (j,y s) = b) ⊆
        univ.filter fun s => ratio c i d s = v * ratio c j t b.2 ^ k from by
      intro s hs
      obtain ⟨ha, hb⟩ := mem_filter.mp hs
      have hy : y s = b.2 := congrArg Prod.snd hb
      exact mem_filter.mpr ⟨mem_univ _, by rw [eq s ha, hy]⟩)).trans (fib _))
  obtain ⟨S, sub', size', hs⟩ := thin U _ (fun s => (j,y s+t)) inj
    (fun s hs => second s (sub hs))
    (fun b => (card_le_card (show (U.filter fun s => (j,y s+t) = b) ⊆
        univ.filter fun s => ratio c i d s = v * ratio c j t (b.2-t) ^ k from by
      intro s hs
      obtain ⟨ha, hb⟩ := mem_filter.mp hs
      have hy : y s = b.2-t := eq_sub_of_add_eq (congrArg Prod.snd hb)
      exact mem_filter.mpr ⟨mem_univ _, by rw [eq s (sub ha), hy]⟩)).trans (fib _))
  refine ⟨S, y, ?_, fun x hx => eq x (sub (sub' hx)), fun x hx z hz =>
    ⟨hu x (sub' hx) z (sub' hz), hs x hx z hz⟩⟩
  change A.card ≤ _
  omega

end PolylogExtractors.Amplify.Masked

end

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

/-- Candidate `n` violates nonvanishing or a bound on ratio fibers or overlaps. -/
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

/-- The first successful table in binary coefficient order, or the table at index zero
if none succeeds. -/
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
