module

public import PEMaskTagCloud

public section
noncomputable section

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
