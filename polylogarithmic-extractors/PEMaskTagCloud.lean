module

public import PECloud
public import PECloudMasks
public import PETaggedBridge

public section
noncomputable section

/-! # Integral deficits for arbitrary large address widths -/

section

namespace PolylogExtractors.Tagged

open Amplify

/-- The two deficits are rounded together to preserve their exact ratio. -/
structure Room (e f l g μ L : ℕ) : Prop where
  he : 100 ≤ e
  hμ : 10*g ≤ μ
  small : 1000*μ ≤ e*g
  hm : 0 < 2*l*f
  hL : 0 < L
  ratio : e*L = μ*(2*l*f)
  budget : 10^14*L ≤ g*(2*l*f)
  shape : 3*e = 2*f
  cover : g*(2*l*f) ≤ 10^15*L
  wide : 2*(e*g) ≤ L
  cost : load (10^15) (by decide) * μ ≤ L
  addr : e*g ≤ 10^15*μ

/-- One lower bound for the number of field pairs works at every width. -/
@[expose] def minPairs : ℕ := 2*10^15 + load (10^15) (by decide)

theorem room {e f l g : ℕ} (he : 10^16 ≤ e) (hl : minPairs ≤ l)
    (hg : 1 ≤ g) (hf : 3*e = 2*f) : ∃ μ L, Room e f l g μ L := by
  let t := e / 10^15 + 1
  have low : e ≤ 10^15*t := (Nat.lt_mul_div_succ e (by decide : 0 < 10^15)).le
  have high : 10^14*t ≤ e := by
    have hm : 10^15*(e/10^15) ≤ e := Nat.mul_div_le _ _
    unfold t
    omega
  have pos : 10 ≤ t := by omega
  let μ := t*g
  have addr : e*g ≤ 10^15*μ := by
    rw [show 10^15*μ = (10^15*t)*g by rw [mul_assoc]]
    exact Nat.mul_le_mul_right g low
  have lim : 10^14*μ ≤ e*g := by
    rw [show 10^14*μ = (10^14*t)*g by rw [mul_assoc]]
    exact Nat.mul_le_mul_right g high
  let L := (3*l)*μ
  have scale : 2*l*f = (3*l)*e := by rw [show 2*l*f = l*(2*f) by ring, ← hf]; ring
  have rel (n : ℕ) : n*L = (3*l)*(n*μ) := mul_left_comm _ _ _
  have dim : g*(2*l*f) = (3*l)*(e*g) := by rw [scale]; ring
  have ten : 10*g ≤ μ := Nat.mul_le_mul_right g pos
  unfold minPairs at hl
  refine ⟨μ, L, by omega, ten, by omega, Nat.mul_pos (by omega) (by omega),
    Nat.mul_pos (by omega) (by omega), ?_, ?_, hf, ?_, ?_, Nat.mul_le_mul_right μ (by omega), addr⟩
  · rw [rel, scale]; ring
  · rw [rel, dim]
    exact Nat.mul_le_mul_left _ lim
  · rw [rel, dim]
    exact Nat.mul_le_mul_left _ addr
  · refine (Nat.mul_le_mul_left 2 addr).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right μ (by omega)

end PolylogExtractors.Tagged

end

/-! ## Bias on a product of conditioned sets -/

section

namespace PolylogExtractors.Amplify.Chord

open Classical Finset Module Six Boxes
local notation "𝔽" => ZMod 2

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {d ca cd : ℕ}

variable {κ ι K : Type} {e f l : ℕ}
  [Field K] [Algebra 𝔽 K] [Fintype K] [CharP K 2] [Fintype ι] [DecidableEq ι]
  {c : κ → Word e → K} {ig ib : ι → κ}
  {β γ : ι → K →ₗ[𝔽] 𝔽} {a : X → Address ι e} {b : Y → Address ι e}
  {x x' : X → V ι K l} {y y' : Y → V ι K l}

end PolylogExtractors.Amplify.Chord

end

/-! ## The ratio test on distinct pairs of tags and addresses -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset

variable {ι K : Type} [Field K] {e f : ℕ}

/-- The two witnessing points must differ. Their tags may coincide. -/
@[expose] def overlap (c : ι → Word e → K) (i j : ι)
    (d t : Word e) (v : K) (k : ℕ) : Finset (Word e) :=
  univ.filter fun s => ∃ y, ¬ (i = j ∧ s = y) ∧
    ratio c i d s = v * ratio c j t y ^ k

/-- The fibre and overlap tests on a single table. -/
@[expose] def Clear (f : ℕ) (c : ι → Word e → K) : Prop :=
  (∀ i s, c i s ≠ 0) ∧
  (∀ i d, d ≠ 0 → ∀ z : K,
    (univ.filter fun s => ratio c i d s = z).card ≤ 30) ∧
  ∀ i j d, d ≠ 0 → ∀ t v, v ≠ 0 → ∀ a : Fin f,
    (overlap c i j d t v (2 ^ a.val)).card ≤ 2 ^ (17 * e / 20)

theorem Clear.separated {c : ι → Word e → K} (h : Clear f c) : Separated f c := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro i j hij d hd t v hv a
  refine (card_le_card ?_).trans (h.2.2 i j d hd t v hv a)
  intro s hs
  obtain ⟨_, y, hy⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_univ _, y, fun eq => hij eq.1, hy⟩

end PolylogExtractors.Amplify.Masked

end

/-! ## Scalar matches witnessed at different tag and address pairs -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Module Finset
local notation "𝔽" => ZMod 2

variable {K E ι : Type} [Field K] [AddCommGroup E] [Module K E] [Module 𝔽 E]
  (U : E ≃ₗ[𝔽] E)

variable [Fintype K] {e f : ℕ}

/-- Distinct first scalars with at least one cheap mate at the second tag. -/
@[expose] def liveScalars (c : ι → Word e → K) (i j : ι) (d d' : Word e) (l l' : K) :
    Finset K :=
  univ.filter fun z =>
    ∃ s y, ¬ (i = j ∧ s = y) ∧ z = l * ratio c i d s ∧
      mateCost U z (l' * ratio c j d' y) * 1000 < finrank 𝔽 E

variable {c : ι → Word e → K} {i j : ι} {d d' : Word e} {l l' : K}

theorem mem_liveScalars {z : K} :
    z ∈ liveScalars U c i j d d' l l' ↔
      ∃ s y, ¬ (i = j ∧ s = y) ∧ z = l * ratio c i d s ∧
        mateCost U z (l' * ratio c j d' y) * 1000 < finrank 𝔽 E := by
  rw [liveScalars, mem_filter, and_iff_right (mem_univ _)]

/-- The set counts scalars, with repeated occurrences at different addresses counted once.
The second offset is unrestricted, including zero. -/
theorem mates [CharP K 2] [FiniteDimensional 𝔽 E]
    (hq : Fintype.card K = 2 ^ f) (hef : 3 * e = 2 * f) (he : 100 ≤ e)
    (sep : Clear f c) (hd : d ≠ 0) (d' : Word e)
    (hl : l ≠ 0) (hl' : l' ≠ 0) :
    (liveScalars U c i j d d' l l').card ≤ 2 ^ (17 * e / 20) := by
  let S := liveScalars U c i j d d' l l'
  change S.card ≤ _
  by_contra! h
  have large : Fintype.card K < S.card ^ 2 := by
    calc
      Fintype.card K = 2 ^ f := hq
      _ ≤ (2 ^ (17 * e / 20)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ < S.card ^ 2 := Nat.pow_lt_pow_left h (by decide)
  have cheap (z : K) (hz : z ∈ S) : ∃ z', mateCost U z z' * 1000 < finrank 𝔽 E := by
    obtain ⟨_, y, _, _, hy⟩ := (mem_liveScalars U).mp hz
    exact ⟨l' * ratio c j d' y, hy⟩
  have powers := mateCost_frobenius U S large cheap
  rw [hq, Nat.log_pow (by decide : 1 < 2)] at powers
  obtain ⟨_, a, ha⟩ := powers
  let v := l⁻¹ * l' ^ (2 ^ a.val : ℕ)
  have hv : v ≠ 0 := mul_ne_zero (inv_ne_zero hl) (pow_ne_zero _ hl')
  let T := overlap c i j d d' v (2 ^ a.val)
  have bound : T.card ≤ 2 ^ (17 * e / 20) := sep.2.2 i j d hd d' v hv a
  have cover : S ⊆ T.image (fun s => l * ratio c i d s) := by
    intro z hz
    obtain ⟨s, y, apart, rfl, hy⟩ := (mem_liveScalars U).mp hz
    refine mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, y, apart, ?_⟩, rfl⟩
    have eq := (ha _ _ hy).2
    rw [mul_pow] at eq
    calc
      ratio c i d s = l⁻¹ * (l * ratio c i d s) := by
        rw [← mul_assoc, inv_mul_cancel₀ hl, one_mul]
      _ = v * ratio c j d' y ^ (2 ^ a.val : ℕ) := by rw [eq, ← mul_assoc]
  exact h.not_ge ((card_le_card cover).trans (card_image_le.trans bound))

end PolylogExtractors.Amplify.Masked

end

/-! ## Counting words that hit the short lists at one site in two hundred -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] {e μ : ℕ}

/-- Remove address agreements and sites with high rank cost from the singles. -/
theorem misses {M S D B : Finset ι} (he : 0 < e)
    (hsmall : 10^6 * μ ≤ e * Fintype.card ι)
    (hD : D.card * e ≤ 5 * μ) (hB : B.card * 1000 ≤ Fintype.card ι)
    (good : Fintype.card ι ≤ 100 * S.card) (cover : M ⊆ Sᶜ ∪ (D ∪ B)) :
    M.card * 200 ≤ 199 * Fintype.card ι := by
  have fixed : D.card * 1000 ≤ Fintype.card ι := by
    apply Nat.le_of_mul_le_mul_right _ he
    rw [Nat.mul_right_comm, Nat.mul_comm (Fintype.card ι)]
    refine (Nat.mul_le_mul_right 1000 hD).trans (le_trans ?_ hsmall)
    rw [Nat.mul_right_comm 5]
    exact Nat.mul_le_mul_right μ (by decide)
  have total := (card_le_card cover).trans (card_union_le Sᶜ (D ∪ B))
  have split := card_add_card_compl S
  have exceptions := card_union_le D B
  omega

/-- One successful site in 200 saves 3/4000 of the full exponent. -/
private theorem scalar_word_exponent {g k r : ℕ} (split : k + r = g) (hk : k * 200 ≤ 199*g) :
    e * k + (17 * e / 20) * r ≤ 3997 * (e * g) / 4000 := by
  have total := congrArg (e * ·) split
  rw [Nat.mul_add] at total
  have exceptional := Nat.mul_le_mul_left e hk
  rw [← Nat.mul_assoc, Nat.mul_left_comm e 199] at exceptional
  have ordinary := Nat.mul_le_mul_right r (Nat.div_mul_le_self (17 * e) 20)
  rw [Nat.mul_right_comm, Nat.mul_assoc 17] at ordinary
  omega

variable (U L : ι → Finset X) {S : Finset (ι → X)}

/-- Count the possible exceptional sets and then the choices at each site. -/
theorem scalar_word_card_le
    (hU : ∀ i, (U i).card ≤ 2 ^ e) (hL : ∀ i, (L i).card ≤ 2 ^ (17 * e / 20))
    (alphabet : ∀ t ∈ S, ∀ i, t i ∈ U i)
    (miss : ∀ t ∈ S, (univ.filter fun i => t i ∉ L i).card * 200 ≤ 199 * Fintype.card ι) :
    S.card ≤ 2 ^ (Fintype.card ι + 3997 * (e * Fintype.card ι) / 4000) := by
  let sets := univ.filter fun D : Finset ι => D.card * 200 ≤ 199 * Fintype.card ι
  let words (D : Finset ι) := Fintype.piFinset (D.piecewise U L)
  have cover : S ⊆ sets.biUnion words := by
    intro t ht
    let D := univ.filter fun i => t i ∉ L i
    refine mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨mem_univ _, miss t ht⟩, ?_⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ D
    · rw [piecewise_eq_of_mem _ _ _ hi]
      exact alphabet t ht i
    rw [piecewise_eq_of_notMem _ _ _ hi]
    exact byContradiction fun hn => hi (mem_filter.mpr ⟨mem_univ _, hn⟩)
  have count (D : Finset ι) (hD : D ∈ sets) :
      (words D).card ≤ 2 ^ (3997 * (e * Fintype.card ι) / 4000) := by
    unfold words
    rw [Fintype.card_piFinset, ← prod_mul_prod_compl D]
    have hin (i : ι) (hi : i ∈ D) : (D.piecewise U L i).card ≤ 2 ^ e := by
      rw [piecewise_eq_of_mem _ _ _ hi]
      exact hU i
    have hout (i : ι) (hi : i ∈ Dᶜ) : (D.piecewise U L i).card ≤ 2 ^ (17 * e / 20) := by
      rw [piecewise_eq_of_notMem _ _ _ (mem_compl.mp hi)]
      exact hL i
    refine (Nat.mul_le_mul (prod_le_pow_card _ _ _ hin) (prod_le_pow_card _ _ _ hout)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (scalar_word_exponent (card_add_card_compl D) (mem_filter.mp hD).2)
  rw [pow_add]
  refine (card_le_card cover).trans ((card_biUnion_le_card_mul sets words _ count).trans ?_)
  exact Nat.mul_le_mul_right _ ((card_le_univ sets).trans_eq Fintype.card_finset)

/-- This contradicts the lower bound for the number of distinct scalar words. -/
theorem few_scalar_words (hg : 0 < Fintype.card ι)
    (hμ : 10 * Fintype.card ι ≤ μ) (hsmall : 10^6 * μ ≤ e * Fintype.card ι)
    (hU : ∀ i, (U i).card ≤ 2 ^ e) (hL : ∀ i, (L i).card ≤ 2 ^ (17 * e / 20))
    (alphabet : ∀ t ∈ S, ∀ i, t i ∈ U i)
    (miss : ∀ t ∈ S, (univ.filter fun i => t i ∉ L i).card * 200 ≤ 199 * Fintype.card ι) :
    S.card * 2 ^ (9 * μ) < 2 ^ (e * Fintype.card ι) := by
  refine (Nat.mul_le_mul_right _ (scalar_word_card_le U L hU hL alphabet miss)).trans_lt ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end PolylogExtractors.Amplify.Masked

end

/-! ## Recovering the sites from the four-corner scalar words -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset Module Six
local notation "𝔽" => ZMod 2

variable {κ K E : Type} [Field K] [Fintype K] [CharP K 2]
  [AddCommGroup E] [Module K E] [Module 𝔽 E]
  {e f : ℕ} {c : κ → Word e → K}

/-- A matched pair at distinct tagged addresses gives one list for all address pairs.
At a zero first offset we use the empty list and count the site as exceptional. -/
theorem scalar_mate_list [FiniteDimensional 𝔽 E] (T : E ≃ₗ[𝔽] E)
    {i j : κ} {d d' s s' : Word e} {l l' : K} {v w : Word e → K}
    (hq : Fintype.card K = 2 ^ f) (hef : 3 * e = 2 * f) (he : 100 ≤ e)
    (sep : Clear f c) (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hv : ∀ t, v t = l * ratio c i d (s + t))
    (hw : ∀ t, w t = l' * ratio c j d' (s' + t)) :
    ∃ A : Finset K, A.card ≤ 2 ^ (17 * e / 20) ∧
      ∀ x y, d ≠ 0 → ¬ (i = j ∧ s+x = s'+y) →
        1000 * mateCost T (v x) (w y) < finrank 𝔽 E → v x ∈ A := by
  by_cases hd : d = 0
  · exact ⟨∅, by simp, fun _ _ h => (h hd).elim⟩
  refine ⟨_, mates (i := i) (j := j) T hq hef he sep hd d' hl hl', ?_⟩
  intro x y _ apart cost
  rw [hv, hw, Nat.mul_comm 1000] at cost
  rw [hv, mem_liveScalars]
  exact ⟨s + x, s' + y, apart, rfl, cost⟩

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] {μ L : ℕ}

/-- Only pairs across the two halves will be joined by the matching. -/
@[expose] def singles (ig ib : ι → κ) (a b : ι → Word e) : Finset ι :=
  univ.filter fun i => ∀ j, ¬ (ig i = ib j ∧ a i = b j)

/-- Too many first scalar words occur for a single invertible map to
intertwine all pairs within the four-corner rank bound. -/
theorem scalar_words_contradiction
    (v w : ι → Word e → K) (P : (ι → E) ≃ₗ[𝔽] (ι → E))
    {ig ib : ι → κ} {dg db sg sb : ι → Word e} {l l' : ι → K}
    {U : Finset Y} {b b' : Y → ι → Word e}
    (hg : 0 < Fintype.card ι) (he : 100 ≤ e) (hμ : 10 * Fintype.card ι ≤ μ)
    (hm : 0 < finrank 𝔽 E)
    (hL : 0 < L) (scale : e * L = μ * finrank 𝔽 E)
    (budget : 10 ^ 14 * L ≤ Fintype.card ι * finrank 𝔽 E)
    (hq : Fintype.card K = 2 ^ f) (hef : 3 * e = 2 * f)
    (sep : Clear f c)
    (safe : ∀ y ∈ U, Fintype.card ι ≤
      100 * (singles ig ib (sg + b y) (sb + b' y)).card)
    (hd : (univ.filter fun i => dg i = 0).card * e ≤ 5 * μ)
    (hl : ∀ i, l i ≠ 0) (hl' : ∀ i, l' i ≠ 0)
    (hv : ∀ i t, v i t = l i * ratio c (ig i) (dg i) (sg i + t))
    (hw : ∀ i t, w i t = l' i * ratio c (ib i) (db i) (sb i + t))
    (many : 2 ^ (e * Fintype.card ι) ≤
      (U.image fun y i => v i (b y i)).card * 2 ^ (9 * μ))
    (hr : ∀ y ∈ U, rk ((scales E fun i => w i (b' y i)).comp P.toLinearMap -
      P.toLinearMap.comp (scales E fun i => v i (b y i))) ≤ 72 * L) : False := by
  let : FiniteDimensional 𝔽 E := Module.finite_of_finrank_pos hm
  have hsmall : 10^6 * μ ≤ e * Fintype.card ι := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [Nat.mul_assoc, ← scale, Nat.mul_left_comm (10^6), Nat.mul_assoc e]
    exact Nat.mul_le_mul_left e ((Nat.mul_le_mul_right L (by decide : 10^6 ≤ 10^14)).trans budget)
  have ep : 0 < e := lt_of_lt_of_le (by decide) he
  obtain ⟨π, T, few⟩ := scalar_words_matching (B := fun y i => w i (b' y i))
    v P ep hμ hm hL scale budget many hr
  choose A size hit using fun i =>
    scalar_mate_list (i := ig i) (j := ib (π i)) (T i) hq hef he sep
      (hl i) (hl' (π i)) (hv i) (hw (π i))
  refine many.not_gt (few_scalar_words (fun i => univ.image (v i)) A hg hμ hsmall
    ?_ size ?_ ?_)
  · intro i
    exact card_image_le.trans_eq (by simp [Word, ZMod.card])
  · intro z hz i
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ (b y i))
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  have bound := few y hy
  rw [Nat.mul_comm 1000] at bound
  refine misses ep hsmall hd bound.le (safe y hy) ?_
  intro i hi
  apply mem_union.mpr
  by_cases hs : i ∈ singles ig ib (sg + b y) (sb + b' y)
  swap
  · exact Or.inl (mem_compl.mpr hs)
  refine Or.inr (mem_union.mpr ?_)
  by_cases h : dg i = 0
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine Or.inr (mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun low => ?_⟩)
  exact (mem_filter.mp hi).2 (hit i (b y i) (b' y (π i)) h
    ((mem_filter.mp hs).2 (π i)) low)

end PolylogExtractors.Amplify.Masked

end
