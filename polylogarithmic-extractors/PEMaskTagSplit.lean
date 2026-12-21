module

public import PECloudMasks
public import PETaggedBridge
import PECloud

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

/-! # The mass of edges with small rank -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset Module Six Boxes
local notation "𝔽" => ZMod 2

variable {κ K E : Type} [Field K] [Fintype K] [CharP K 2]
  [AddCommGroup E] [Module K E] [Module 𝔽 E]
  {e f : ℕ} {c : κ → Word e → K}
  {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y] {μ L : ℕ}

/-- The edge mass is at most `1 / 2 ^ μ`. Only the addresses
`a` and `b` on the controlled sites need tuple mass bounds. -/
theorem masked_flight {ig ib : ι → κ}
    (hg : 0 < Fintype.card ι) (he : 100 ≤ e) (hμ : 10 * Fintype.card ι ≤ μ)
    (hm : 0 < finrank 𝔽 E)
    (hL : 0 < L) (scale : e * L = μ * finrank 𝔽 E)
    (budget : 10 ^ 14 * L ≤ Fintype.card ι * finrank 𝔽 E)
    (hq : Fintype.card K = 2 ^ f) (hef : 3 * e = 2 * f)
    (sep : Clear f c)
    {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (mp : wt p univ ≤ 1)
    (hq' : ∀ y, 0 ≤ q y) (mq : wt q univ ≤ 1)
    {a a' : X → ι → Word e} {b b' : Y → ι → Word e}
    (capA : ∀ w, wt p (univ.filter fun x => a x = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (capB : ∀ w, wt q (univ.filter fun y => b y = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (P : X → (ι → E) ≃ₗ[𝔽] (ι → E)) (Q : Y → (ι → E) →ₗ[𝔽] (ι → E))
    {h h' : ι → K} (hh : ∀ i, h i ≠ 0) (hh' : ∀ i, h' i ≠ 0)
    (R : X → Y → Prop)
    (safe : ∀ x y, R x y → Fintype.card ι ≤
      100 * (singles ig ib (a x + b y) (a' x + b' y)).card)
    (hr : ∀ x y, R x y →
      rk ((scales E (edgeScalars c ib h' (a' x) (b' y))).comp (Q y) -
        (P x).toLinearMap.comp (scales E (edgeScalars c ig h (a x) (b y)))) ≤ 18 * L) :
    (∑ x, ∑ y, if R x y then p x * q y else 0) ≤ 1 / (2 : ℝ) ^ μ := by
  apply le_of_not_gt
  intro edges
  obtain ⟨x, x₀, U, _, _, mass, adj, agree⟩ :=
    common_neighborhood hg hμ hp mp hq' mq capA R edges
  have pos : 0 < wt q U := lt_of_lt_of_le (by positivity) mass
  obtain ⟨y₀, hy₀⟩ := nonempty_of_sum_ne_zero (s := U) (f := q) pos.ne'
  let dg (i : ι) := a x i + a x₀ i
  let D := univ.filter fun i => dg i = 0
  have hd : D.card * e ≤ 5 * μ := by
    rw [Nat.mul_comm]
    simpa only [D, dg, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] using agree
  let v := cornerScalar c ig (a x) (a x₀) (b y₀)
  let w := cornerScalar c ib (a' x) (a' x₀) (b' y₀)
  have hl := cornerFactor_ne_zero sep.separated ig (a x) (a x₀) (b y₀)
  have hl' := cornerFactor_ne_zero sep.separated ib (a' x) (a' x₀) (b' y₀)
  have fibers : ∀ i ∉ D, ∀ z, (univ.filter fun t => v i t = z).card ≤ 30 := by
    intro i hi z
    have hd' : dg i ≠ 0 := fun eq => hi (mem_filter.mpr ⟨mem_univ _, eq⟩)
    exact scaled_ratio_fiber_le sep.separated (ig i) hd' (hl i) (a x i) z
  have many := many_scalar_words v D hg hμ hd fibers hq' capB mass
  refine scalar_words_contradiction v w (P x) (U := U) (b := b) (b' := b')
    (dg := dg) (db := fun i => a' x i + a' x₀ i) (sg := a x) (sb := a' x)
    (ig := ig) (ib := ib) hg he hμ hm hL scale budget hq hef sep
    (fun y hy => safe x y (adj y hy).1)
    hd hl hl' (fun _ _ => rfl) (fun _ _ => rfl) many ?_
  intro y hy
  let : FiniteDimensional 𝔽 E := Module.finite_of_finrank_pos hm
  have good (u : X) (z : Y) (i : ι) : edgeScalars c ig h (a u) (b z) i ≠ 0 :=
    mul_ne_zero (hh i) (sep.1 _ _)
  have bad (u : X) (z : Y) (i : ι) : edgeScalars c ib h' (a' u) (b' z) i ≠ 0 :=
    mul_ne_zero (hh' i) (sep.1 _ _)
  have bound := four_corner_rank
    (fun i => ⟨good x y i, good x₀ y i⟩) (fun i => ⟨good x y₀ i, good x₀ y₀ i⟩)
    (fun i => ⟨bad x y i, bad x₀ y i⟩) (fun i => ⟨bad x y₀ i, bad x₀ y₀ i⟩)
    (hr x y (adj y hy).1) (hr x₀ y (adj y hy).2.1)
    (hr x y₀ (adj y₀ hy₀).1) (hr x₀ y₀ (adj y₀ hy₀).2.1)
  rw [four_corner_scalars c ib hh', four_corner_scalars c ig hh,
    ← Nat.mul_assoc 4 18 L] at bound
  exact bound

end PolylogExtractors.Amplify.Masked

end

/-! ## Conditional bias of a product of marked characters -/

section

namespace PolylogExtractors.Amplify.Masked

open Classical Finset Module Six Boxes
local notation "𝔽" => ZMod 2

variable {κ K ι : Type} {e f : ℕ}

variable [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [CharP K 2]
  {E : Type} [AddCommGroup E] [Module K E] [Module 𝔽 E] [FiniteDimensional 𝔽 E]
  {c : κ → Word e → K} {ig ib : ι → κ} {h h' : ι → K}
  {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {μ L T : ℕ}

/-- An address mask is enough if it forces many single sites on each
piece that contributes a nonzero term. -/
theorem masked_bias
    (hg : 0 < Fintype.card ι) (he : 100 ≤ e) (hμ : 10 * Fintype.card ι ≤ μ)
    (hm : 0 < finrank 𝔽 E)
    (hL : 0 < L) (hscale : e * L = μ * finrank 𝔽 E)
    (budget : 10 ^ 14 * L ≤ Fintype.card ι * finrank 𝔽 E)
    (size : Fintype.card K = 2 ^ f) (hef : 3 * e = 2 * f)
    (sep : Clear f c)
    (hT : 1 ≤ T) (room : finrank 𝔽 (ι → E) ≤ T*L)
    (width : 2 * (e * Fintype.card ι) ≤ L) (fit : load T hT * μ ≤ L)
    (hh : ∀ i, h i ≠ 0) (hh' : ∀ i, h' i ≠ 0)
    (hp : Source p 0) (hq : Source q 0)
    {a : X → Address ι e} {b : Y → Address ι e}
    {x x' : X → ι → E} {y y' : Y → ι → E}
    (capA : ∀ w, wt p (univ.filter fun i => (a i).1 = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (capB : ∀ w, wt q (univ.filter fun j => (b j).1 = w) ≤
      2 ^ μ / 2 ^ (e * Fintype.card ι))
    (capX : ∀ z, wt p (univ.filter fun i => x i = z) ≤
      2 ^ L / 2 ^ finrank 𝔽 (ι → E))
    (capY : ∀ z, wt q (univ.filter fun j => y j = z) ≤
      2 ^ L / 2 ^ finrank 𝔽 (ι → E))
    {M : X → Y → ℝ} (absM : ∀ i j, |M i j| ≤ 1)
    (safe : ∀ i j, M i j ≠ 0 → Fintype.card ι ≤
      100 * (singles ig ib ((a i).1 + (b j).1) ((a i).2 + (b j).2)).card)
    {J : (ι → E) ≃ₗ[𝔽] Dual 𝔽 (ι → E)}
    (form : AddressForm J c ig ib h h' a b x x' y y' M) :
    |∑ i, ∑ j, p i * q j * M i j| ≤ 1/(2:ℝ)^μ + 1/2^μ + 2*(1/2^L) := by
  have car : Fintype.card (Address ι e) ≤ 2^L := by
    rw [address_card]
    exact Nat.pow_le_pow_right (by decide) width
  obtain ⟨S⟩ := chamber_selection hp.1 a x x' car hT room (fun z => weight_cap (capX z))
  obtain ⟨V⟩ := chamber_selection hq.1 b y y' car hT room (fun z => weight_cap (capY z))
  let A := witness S
  let D := witness V
  let R (i : S.parts) (j : V.parts) :=
    1/(2:ℝ)^μ < |∑ u, ∑ v, cond p i.val u * cond q j.val v * M u v|
  refine Selection.aggregate S V hp hq M absM R (by positivity) (by positivity) ?_
    (fun _ _ r => le_of_not_gt r)
  refine masked_flight (E := E) (ig := ig) (ib := ib)
    hg he hμ hm hL hscale budget size hef sep
    (fun i => (S.pos i).le) (S.sum_le hp) (fun j => (V.pos j).le) (V.sum_le hq)
    (a := fun i => (A i).addr.1) (a' := fun i => (A i).addr.2)
    (b := fun j => (D j).addr.1) (b' := fun j => (D j).addr.2) ?_ ?_
    (fun i => bridge J (A i).g (A i).b) (fun j => extension (D j).g (D j).b)
    hh hh' R ?_ ?_
  · intro w
    exact weight_cap <| (S.fibre_le hp.1 (a := fun i => (a i).1) _ (fun i u hu =>
      congrArg Prod.fst ((A i).constant u hu)) w).trans (weight_cap (capA w))
  · intro w
    exact weight_cap <| (V.fibre_le hq.1 (a := fun j => (b j).1) _ (fun j u hu =>
      congrArg Prod.fst ((D j).constant u hu)) w).trans (weight_cap (capB w))
  · intro i j r
    by_contra bad
    have van : (∑ u, ∑ v, cond p i.val u * cond q j.val v * M u v) = 0 := by
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      by_cases hu : u ∈ i.val
      · by_cases hv : v ∈ j.val
        · have hz : M u v = 0 := by
            by_contra hn
            have lim := safe u v hn
            rw [(A i).constant u hu, (D j).constant v hv] at lim
            exact bad lim
          rw [hz, mul_zero]
        · simp [Boxes.cond, hv]
      · simp [Boxes.cond, hu]
    unfold R at r
    rw [van, abs_zero] at r
    exact r.not_ge (by positivity)
  intro i j r
  exact Chamber.test J _ _ (A i) (D j) (is_source hp.1 (S.pos i))
    (is_source hq.1 (V.pos j)) (by omega) hT fit
    (scales_invertible E fun k => mul_ne_zero (hh k) (sep.1 _ _))
    (form _ _) r

end PolylogExtractors.Amplify.Masked

end

/-! ## The half-site bound for a product of two blocks -/

section

open Classical Finset Module

namespace PolylogExtractors.Tagged

open Amplify Amplify.Chord Boxes Amplify.Masked

local notation "𝔽" => ZMod 2

variable {κ K X : Type} {g e f l μ L : ℕ}
  [Field K] [Algebra 𝔽 K] [Fintype K] [CharP K 2] [Fintype X]
  {c : κ → Word e → K} {ig ib : Fin g → κ}
  {β γ : Fin g → K →ₗ[𝔽] 𝔽}
  {a : X → Address (Fin g) e} {x x' : X → V (Fin g) K l}
  {p q : X → ℝ}

omit [Fintype K] [CharP K 2] [Fintype X] in
private theorem with_mask {m m' : Fin g → K} {M : X → X → ℝ}
    {J : V (Fin g) K l ≃ₗ[𝔽] Dual 𝔽 (V (Fin g) K l)}
    (h : AddressForm J c ig ib m m' a a x x' x x' M)
    {u v : X → ℝ} (hu : Weight u) (hv : Weight v)
    (W : Address (Fin g) e → Address (Fin g) e → ℝ)
    (hw : ∀ A D, |W A D| ≤ 1) :
    AddressForm J c ig ib m m' a a x x' x x'
      (fun i j => u i * v j * (W (a i) (a j) * M i j)) := by
  intro A D
  obtain ⟨b, d, hb, hd, he⟩ := h A D
  refine ⟨fun i => W A D * (u i * b i), fun j => v j * d j, ?_, ?_, ?_⟩
  · intro i
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (hw A D)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans (hb i))
  · intro j
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv j)).trans (hd j)
  · intro i j hi hj
    dsimp only
    rw [he i j hi hj, hi, hj]
    ac_rfl

/-- Only the first block needs the two marginal entropy bounds. -/
theorem masked_pair (size : Fintype.card K = 2 ^ f) (sep : Clear f c)
    (hβ : ∀ i, β i ≠ 0) (hγ : ∀ i, γ i ≠ 0)
    (hg : 1 ≤ g) (r : Room e f l g μ L)
    (hp : Source p 0) (hq : Source q 0)
    (capA : ∀ w, wt p (univ.filter fun i => (a i).1 = w) ≤ 2^μ / 2^(e*g))
    (capB : ∀ w, wt q (univ.filter fun i => (a i).1 = w) ≤ 2^μ / 2^(e*g))
    (capX : ∀ z, wt p (univ.filter fun i => x i = z) ≤ 2^L / 2^(g*(2*l*f)))
    (capY : ∀ z, wt q (univ.filter fun i => x i = z) ≤ 2^L / 2^(g*(2*l*f)))
    (W : Address (Fin g) e → Address (Fin g) e → ℝ)
    (hw : ∀ A D, |W A D| ≤ 1)
    (safe : ∀ i j, W (a i) (a j) ≠ 0 → g ≤
      100 * (singles ig ib ((a i).1 + (a j).1) ((a i).2 + (a j).2)).card)
    (u v : X → ℝ) (hu : Weight u) (hv : Weight v) :
    |∑ i, ∑ j, p i * q j * (u i * v j * (W (a i) (a j) *
      pair c ig ib β γ a a x x' x x' i j))| ≤
      1/(2:ℝ)^μ + 1/2^μ + 2*(1/2^L) := by
  let i : Fin g := ⟨0, hg⟩
  obtain ⟨m, hm, h⟩ := multipliers (β i) (hβ i) β hβ
  obtain ⟨m', hm', h'⟩ := multipliers (β i) (hβ i) γ hγ
  have form := with_mask (pair_factor c ig ib β γ a a x x' x x' (β i) (hβ i) m h m' h') hu hv W hw
  have dim : finrank 𝔽 (V (Fin g) K l) = g*(2*l*f) := by
    rw [finrank_pi_fintype]
    simp only [finrank_E size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine masked_bias (E := E K l) (by rw [Fintype.card_fin]; exact hg) r.he (by simpa using r.hμ)
    (by rw [finrank_E size]; exact r.hm) r.hL
    (by rw [finrank_E size]; exact r.ratio) (by simpa only [finrank_E size,
      Fintype.card_fin] using r.budget) size r.shape sep (by decide : 1 ≤ 10^15)
    (by rw [dim]; exact r.cover) (by simpa using r.wide) r.cost hm hm' hp hq
    (by simpa only [Fintype.card_fin] using capA)
    (by simpa only [Fintype.card_fin] using capB)
    (by intro z; rw [dim]; exact Mosaic.refilter (capX z))
    (by intro z; rw [dim]; exact Mosaic.refilter (capY z)) ?_ ?_ form
  · intro i j
    simp only [pair, abs_mul, block_abs, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (hw _ _)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans (hv j))
  intro i j nz
  rw [Fintype.card_fin]
  exact safe i j fun eq => nz (by rw [eq, zero_mul, mul_zero])

end PolylogExtractors.Tagged

end

/-! ## Reindexing the address mask across the controlled half and its complement -/

section

namespace PolylogExtractors.Tagged

open Classical Finset Amplify Amplify.Masked

/-- A spare coefficient index need only be distinct from the prescribed
half. When the complement has one fewer element, its extra factor is one. -/
theorem split_mask_sites {κ : Type} [Fintype κ] {g h : ℕ} (G : Fin g ↪ Fin h)
    (hg : 1 ≤ g) (half : h ≤ 2*g) (tag : Fin h → κ)
    (room : 2*g ≤ Fintype.card κ) :
    ∃ (j : Fin g → Option (Fin h)) (τ : Option (Fin h) → κ),
      (∀ t, τ (some t) = tag t) ∧
      (∀ i k, j k ≠ some (G i)) ∧ (∀ i, τ (some (G i)) ≠ τ none) ∧
      (∀ t, (∃ i, G i = t) ∨ ∃ k, j k = some t) ∧
      ∀ f : Fin h → ℝ, (∏ t, f t) = (∏ i, f (G i)) * (∏ i, (j i).elim 1 f) := by
  have spare : ∃ c, ∀ i, tag (G i) ≠ c := by
    by_contra! hn
    have surj : Function.Surjective (fun i => tag (G i)) := hn
    have hcard := Fintype.card_le_of_surjective _ surj
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨c, hc⟩ := spare
  let S := univ.map G
  let T := univ \ S
  have fit : Fintype.card T ≤ Fintype.card (Fin g) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    unfold T S
    rw [card_sdiff_of_subset (subset_univ _), card_map, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le fit
  let j : Fin g → Option (Fin h) := Function.extend b (fun t => some t.val) (fun _ => none)
  have used (t : T) : j (b t) = some t.val := b.injective.extend_apply _ _ _
  have unused (k : Fin g) (hk : k ∉ Set.range b) : j k = none := Function.extend_apply' _ _ _ hk
  refine ⟨j, fun z => z.elim c tag, fun _ => rfl, ?_, hc, ?_, ?_⟩
  · intro i k
    by_cases h : k ∈ Set.range b
    · obtain ⟨t, rfl⟩ := h
      rw [used]
      intro eq
      have heq : t.val = G i := Option.some.inj eq
      exact (mem_sdiff.mp t.property).2 (mem_map.mpr ⟨i, mem_univ _, heq.symm⟩)
    · rw [unused k h]
      exact nofun
  · intro t
    by_cases h : t ∈ S
    · obtain ⟨i, _, hi⟩ := mem_map.mp h
      exact Or.inl ⟨i, hi⟩
    · let q : T := ⟨t, mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
      exact Or.inr ⟨b q, used q⟩
  · intro f
    rw [← prod_sdiff (subset_univ S), mul_comm, ← prod_coe_sort T f]
    unfold S
    rw [prod_map]
    refine congrArg ((∏ i, f (G i)) * ·) ?_
    refine Fintype.prod_of_injective b b.injective _ _ ?_ ?_
    · exact fun k hk => congrArg (fun o : Option (Fin h) => o.elim 1 f) (unused k hk)
    · exact fun t => congrArg (fun o : Option (Fin h) => o.elim 1 f) (used t).symm

variable {e f l g h : ℕ} (G : Fin g ↪ Fin h) (j : Fin g → Option (Fin h))

/-- Recover the original addresses, ignoring the possible padding. -/
@[expose] def merge (A : (Fin g → Word e) × (Fin g → Word e)) (t : Fin h) : Word e :=
  if u : ∃ i, G i = t then A.1 u.choose else
  if w : ∃ k, j k = some t then A.2 w.choose else 0

theorem merge_addresses (all : ∀ t, (∃ i, G i = t) ∨ ∃ k, j k = some t)
    (x : TagInput e f l h) :
    merge G j (addresses G j x) = fun t => (x t).1 := by
  funext t
  unfold merge
  split
  · rename_i u
    simp only [addresses, u.choose_spec]
  · rename_i n
    have w := (all t).resolve_left n
    rw [dite_eq_left w]
    simp only [addresses, w.choose_spec, Option.elim_some]

private theorem mem_singles {ι κ : Type} [Fintype ι]
    (ig ib : ι → κ) (a b : ι → Word e) (r : ι) :
    r ∈ singles ig ib a b ↔ ∀ k, ¬ (ig r = ib k ∧ a r = b k) := by
  rw [singles, mem_filter, and_iff_right (mem_univ _)]

theorem singles_le (i : Fin h → Word (e/2)) (τ : Option (Fin h) → Fin (2^(e/2)))
    (ht : ∀ t, τ (some t) = idx (i t)) (apart : ∀ r k, j k ≠ some (G r))
    (spare : ∀ r, τ (some (G r)) ≠ τ none) (x y : TagInput e f l h) :
    (univ.filter fun r => TagSingle i
      ((fun t => (x t).1) + (fun t => (y t).1)) (G r)).card ≤
    (singles (fun r => τ (some (G r))) (fun k => τ (j k))
      ((addresses G j x).1 + (addresses G j y).1)
      ((addresses G j x).2 + (addresses G j y).2)).card := by
  refine card_le_card fun r hr => (mem_singles _ _ _ _ _).mpr ?_
  intro k eq
  obtain ⟨it, ad⟩ := eq
  change τ (some (G r)) = τ (j k) at it
  cases hj : j k with
  | none =>
    rw [hj] at it
    exact spare r it
  | some t =>
    rw [hj, ht, ht] at it
    simp only [addresses, Pi.add_apply, hj, Option.elim_some] at ad
    have h : t = G r := (mem_filter.mp hr).2 t (idx_injective it.symm) ad.symm
    exact apart r k (hj.trans (congrArg some h))

end PolylogExtractors.Tagged

end
