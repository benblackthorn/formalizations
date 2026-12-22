module

public import PEChordBlock

public section
noncomputable section

/-! # Word coordinates of the field multiplication and the marked product -/

section

open Classical Finset

namespace PolylogExtractors.Tagged

open Amplify Amplify.Chord
local notation "𝔽" => ZMod 2

variable {e f l h g : ℕ} {K κ : Type} [Field K] [Algebra 𝔽 K]
  (enc : K ≃ₗ[𝔽] Word f)

/-- Multiplication transported to the binary coordinates. -/
@[expose] def times (u v : Word f) : Word f := enc (enc.symm u * enc.symm v)

theorem binary : BinaryFieldProduct (times enc) := by
  refine ⟨K, inferInstance, enc.toAddEquiv, fun x y => ?_⟩
  change enc (enc.symm (enc x) * enc.symm (enc y)) = enc (x*y)
  rw [enc.symm_apply_apply, enc.symm_apply_apply]

/-- Arrange the first and second members of each pair as parallel lists. -/
@[expose] def data (z : TagData f l) : E K l :=
  (fun i => enc.symm (z i).1, fun i => enc.symm (z i).2)

theorem data_injective : Function.Injective (data (l := l) enc) := by
  intro x y h
  exact funext fun i => Prod.ext (enc.symm.injective (congrFun (congrArg Prod.fst h) i))
    (enc.symm.injective (congrFun (congrArg Prod.snd h) i))

theorem data_add (x y : TagData f l) : data enc (x+y) = data enc x + data enc y := by
  exact Prod.ext (funext fun _ => map_add enc.symm _ _) (funext fun _ => map_add enc.symm _ _)

/-- A tag is represented by its integer index. -/
@[expose] def idx (i : Word e) : Fin (2^e) := ⟨number i, Place.number_bound _⟩

theorem idx_injective : Function.Injective (idx (e := e)) :=
  fun _ _ eq => Place.inj (congrArg Fin.val eq)

/-- Encode the same table for all data lengths. -/
@[expose] def table (c : Fin (2^(e/2)) → Word e → K)
    (i : Word (e/2)) (s : Word e) : Word f := enc (c (idx i) s)

theorem local_value (c : Fin (2^(e/2)) → Word e → K)
    (i : Word (e/2)) (x y : Word e × TagData f l) :
    taggedProduct (times enc) (table enc c) i (x+y) =
      enc (c (idx i) (x.1+y.1) * Chord.prod (data enc x.2 + data enc y.2)) := by
  rw [← data_add]
  simp only [taggedProduct, times, table, map_sum, enc.symm_apply_apply,
    Chord.prod, data, Prod.fst_add, Prod.snd_add]

theorem nonzero_form {β : Word f →ₗ[𝔽] 𝔽} (h : β ≠ 0) :
    β.comp enc.toLinearMap ≠ 0 := by
  intro hz
  apply h
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := enc.surjective x
  exact LinearMap.congr_fun hz t

end PolylogExtractors.Tagged

end

/-! ## Converting the fractional entropy slack and the final error -/

section

namespace PolylogExtractors.Tagged

variable {g e μ : ℕ}

private theorem slack_le (h : e*g ≤ 10^15*μ) :
    tagSlack * g * e ≤ (μ : ℝ) := by
  have hw : e*g ≤ 3^36*μ := h.trans (Nat.mul_le_mul_right μ (by decide))
  have hr : (e : ℝ)*g ≤ (3:ℝ)^36*μ := by exact_mod_cast hw
  dsimp only [tagSlack]
  rw [one_div, mul_assoc, inv_mul_le_iff₀ (by positivity), mul_comm (g : ℝ)]
  exact hr

theorem cap_le (h : e*g ≤ 10^15*μ) :
    (2 : ℝ) ^ (-((1-tagSlack)*g*e)) ≤ (2 : ℝ)^μ / 2^(e*g) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (2:ℝ) (e*g), ← Real.rpow_sub two_pos]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  rw [Nat.cast_mul]
  linarith only [slack_le h]

/-- The factor of eight from the complex weights and mask, together with the
four real error terms, costs at most half the fractional deficit. -/
theorem mask_loss {e g μ L : ℕ} (h : e*g ≤ 10^15*μ) (lo : 10 ≤ μ) (hi : μ ≤ L) :
    8 * (1/(2:ℝ)^μ + 1/2^μ + 2*(1/2^L)) ≤ (2:ℝ) ^ (-(tagSlack*g*e/2)) := by
  have hL : 1/(2:ℝ)^L ≤ 1/(2:ℝ)^μ :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hi)
  calc
    _ ≤ (2:ℝ)^5 / (2:ℝ)^μ := by
      simp only [div_eq_mul_inv, one_mul] at hL ⊢
      linarith only [hL]
    _ = (2:ℝ) ^ ((5:ℝ)-μ) := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast]
      norm_num
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      linarith only [slack_le h, show (10 : ℝ) ≤ μ by exact_mod_cast lo]

end PolylogExtractors.Tagged

end

/-! ## The marginal caps in field coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Tagged

open Amplify Amplify.Chord Boxes
local notation "𝔽" => ZMod 2

variable {e f l h g μ L : ℕ} {K : Type} [Field K] [Algebra 𝔽 K]
  (enc : K ≃ₗ[𝔽] Word f) (G : Fin g ↪ Fin h) (j : Fin g → Option (Fin h))

/-- Addresses at the selected sites and their optional partners, with missing entries zeroed. -/
@[expose] def addresses (x : TagInput e f l h) : (Fin g → Word e) × (Fin g → Word e) :=
  (fun i => (x (G i)).1, fun i => (j i).elim 0 (fun t => (x t).1))

/-- Data at the sites selected by `G`, decoded as pairs of field vectors. -/
@[expose] def first (x : TagInput e f l h) : V (Fin g) K l :=
  fun i => data enc (x (G i)).2

/-- Pairs of field vectors at partner sites, using zero for missing partners. -/
@[expose] def remaining (x : TagInput e f l h) : V (Fin g) K l :=
  fun i => (j i).elim 0 (fun t => data enc (x t).2)

theorem caps {p : TagInput e f l h → ℝ} (hp : TagCaps G p)
    (ha : e*g ≤ 10^15*μ) (hd : g*(2*l*f) ≤ 10^15*L) :
    (∀ w, wt p (univ.filter fun i => (addresses G j i).1 = w) ≤ 2^μ / 2^(e*g)) ∧
    (∀ z, wt p (univ.filter fun i => first enc G i = z) ≤ 2^L / 2^(g*(2*l*f))) := by
  constructor
  · intro w
    refine le_trans ?_ ((hp.2.1 w).trans (cap_le ha))
    rw [wt, sum_filter, marginalLaw]
    exact sum_le_sum fun x _ => by
      by_cases hx : (fun i => (x (G i)).1) = w <;> simp [addresses, hx]
  intro z
  let w : Fin g → TagData f l := fun i r => (enc ((z i).1 r), enc ((z i).2 r))
  have eq (i : Fin g) : data enc (w i) = z i := by
    simp [data, w]
  have lim : 2*f*l*g ≤ 10^15*L := by rw [show 2*f*l*g = g*(2*l*f) by ring]; exact hd
  rw [← show 2*f*l*g = g*(2*l*f) by ring]
  refine le_trans ?_ ((hp.2.2 w).trans (cap_le lim))
  rw [wt, sum_filter, marginalLaw]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : first enc G x = z
  · have hw : (fun i => (x (G i)).2) = w :=
      funext fun i => data_injective enc ((congrFun hx i).trans (eq i).symm)
    rw [ite_eq_left hx, ite_eq_left hw]
  rw [ite_eq_right hx]
  split
  · exact hp.1.1 x
  · exact le_rfl

end PolylogExtractors.Tagged

end

/-! ## Recording the retained pieces by their masses -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {X : Type} [Fintype X] {p : X → ℝ} {δ : ℝ} {Q : Finset X → Prop}

/-- A disjoint selection, with the remaining mass accounted for separately. -/
structure Selection (p : X → ℝ) (δ : ℝ) (Q : Finset X → Prop) where
  /-- Discarded points of total weight at most `δ`. -/
  rest : Finset X
  /-- Disjoint retained pieces of positive weight satisfying `Q`. -/
  parts : Finset (Finset X)
  small : wt p rest ≤ δ
  kept : ∀ t ∈ parts, 0 < wt p t ∧ Q t
  partition : ∀ f : X → ℝ, ∑ x, f x =
    (∑ t ∈ parts, ∑ x ∈ t, f x) + ∑ x ∈ rest, f x

omit [Fintype X] in
private theorem split_aux
    (next : ∀ s, δ < wt p s → ∃ t ⊆ s, 0 < wt p t ∧ Q t)
    (s : Finset X) :
    ∃ (r : Finset X) (P : Finset (Finset X)), wt p r ≤ δ ∧
      (∀ t ∈ P, t ⊆ s ∧ 0 < wt p t ∧ Q t) ∧
      ∀ f : X → ℝ, ∑ x ∈ s, f x = (∑ t ∈ P, ∑ x ∈ t, f x) + ∑ x ∈ r, f x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : wt p s ≤ δ
    · exact ⟨s,∅,hs,by simp,by simp⟩
    obtain ⟨t,sub,pos,good⟩ := next s (lt_of_not_ge hs)
    have ne : t.Nonempty := by
      by_contra! e
      simp [e,wt] at pos
    obtain ⟨r,P,hr,hP,hf⟩ := ih (s \ t) (sdiff_ssubset sub ne)
    have notmem : t ∉ P := by
      intro h
      obtain ⟨x,hx⟩ := ne
      exact (mem_sdiff.mp ((hP t h).1 hx)).2 hx
    refine ⟨r,insert t P,hr,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · exact ⟨sub,pos,good⟩
      exact ⟨(hP u h).1.trans sdiff_subset,(hP u h).2⟩
    intro f
    rw [sum_insert notmem,add_assoc,← hf f,add_comm,sum_sdiff sub]

theorem select_parts
    (next : ∀ s, δ < wt p s → ∃ t ⊆ s, 0 < wt p t ∧ Q t) :
    Nonempty (Selection p δ Q) := by
  obtain ⟨r,P,hr,hP,hf⟩ := split_aux next univ
  exact ⟨r,P,hr,fun t h => (hP t h).2,hf⟩

namespace Selection

variable (d : Selection p δ Q)

/-- Weights always refer to the original source. -/
@[expose] def mass (i : d.parts) : ℝ := wt p i.val

theorem pos (i : d.parts) : 0 < d.mass i := (d.kept i i.property).1

theorem total (f : X → ℝ) :
    ∑ x, p x * f x = (∑ i : d.parts, d.mass i * ∑ x, cond p i.val x * f x)
      + ∑ x ∈ d.rest, p x * f x := by
  rw [d.partition (fun x => p x * f x)]
  congr 1
  rw [← sum_attach]
  refine sum_congr rfl fun i _ => ?_
  have hz : wt p i.val ≠ 0 := (d.pos i).ne'
  rw [restrict_sum,mass,mul_div_cancel₀ _ hz]

theorem sum_le (hp : Source p 0) : wt d.mass univ ≤ 1 := by
  have h := d.partition p
  rw [hp.2.1,← sum_attach] at h
  change (1:ℝ) = wt d.mass univ + wt p d.rest at h
  exact (le_add_of_nonneg_right (nn hp.1 _)).trans_eq h.symm

/-- Grouping pieces according to an unchanged address preserves the cap. -/
theorem fibre_le {U : Type} (hp : ∀ x, 0 ≤ p x) {a : X → U} (b : d.parts → U)
    (ha : ∀ i : d.parts, ∀ x ∈ i.val, a x = b i) (u : U) :
    wt d.mass (univ.filter fun i => b i = u) ≤ wt p (univ.filter fun x => a x = u) := by
  let f (x : X) := if a x = u then p x else 0
  have hn (x : X) : 0 ≤ f x := by unfold f; split <;> simp [hp]
  rw [wt,sum_filter,wt,sum_filter]
  change _ ≤ ∑ x, f x
  rw [d.partition f,← sum_attach d.parts]
  refine le_trans ?_ (le_add_of_nonneg_right (nn hn d.rest))
  apply sum_le_sum
  intro i _
  by_cases h : b i = u
  · rw [ite_eq_left h]
    apply le_of_eq
    exact sum_congr rfl fun x hx => by simp [f, ha i x hx, h]
  · rw [ite_eq_right h]
    exact nn hn _

end Selection

end PolylogExtractors.Amplify

end

/-! ## Peeling after fixing one previously chosen address -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes Module Six
local notation "𝔽" => ZMod 2

variable {X U V : Type} [Fintype X] [Fintype U] {p : X → ℝ} {s : Finset X}
  [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V] {L T : ℕ}

/- A remaining mass above the cutoff has at least one substantial address. -/
omit [Fintype X] in
private theorem at_address (a : X → U)
    (hu : Fintype.card U ≤ 2^L) (hs : 1/(2:ℝ)^L < wt p s) :
    ∃ u, 1/(2:ℝ)^(2*L) ≤ wt p (s.filter fun x => a x = u) := by
  by_contra! bad
  have card : (Fintype.card U : ℝ) ≤ 2^L := by exact_mod_cast hu
  apply hs.not_ge
  calc
    wt p s = ∑ u : U, wt p (s.filter fun x => a x = u) := by
      simp only [wt,sum_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : U, 1/(2:ℝ)^(2*L) := sum_le_sum fun u _ => (bad u).le
    _ = Fintype.card U * (1/(2:ℝ)^(2*L)) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (2:ℝ)^L * (1/(2:ℝ)^(2*L)) :=
      mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by rw [two_mul,pow_add]; field_simp

omit [Fintype X] [FiniteDimensional 𝔽 V] in
private theorem range_cap {j : ℕ} (g : Word j →ₗ[𝔽] V) (b : V) (f : X → V)
    (h : ∀ x ∈ s, ∃ z, f x = b + g z) :
    (s.image f).card ≤ 2^rk g := by
  have hv (z : s.image f) : z.val - b ∈ g.range := by
    obtain ⟨y,hy,hyz⟩ := mem_image.mp z.property
    obtain ⟨t,ht⟩ := h y hy
    exact ⟨t,by rw [← hyz, ht, add_sub_cancel_left]⟩
  let e : s.image f → g.range := fun z => ⟨z.val - b, hv z⟩
  have he : Function.Injective e := fun x y heq =>
    Subtype.ext (sub_left_inj.mp (show x.val-b = y.val-b from congrArg Subtype.val heq))
  have hcard := Fintype.card_le_of_injective ((Module.finBasis 𝔽 g.range).equivFun ∘ e)
    ((Module.finBasis 𝔽 g.range).equivFun.injective.comp he)
  rw [Fintype.card_coe] at hcard
  simpa [ZMod.card] using hcard

omit [FiniteDimensional 𝔽 V] in
private theorem enough_rank (hp : ∀ x, 0 ≤ p x) (f : X → V)
    (light : ∀ v, wt p (univ.filter fun x => f x = v) ≤
      2^L/(2:ℝ)^finrank 𝔽 V)
    (hs : 1/(2:ℝ)^(3*L) ≤ wt p s)
    {j : ℕ} (g : Word j →ₗ[𝔽] V) (b : V)
    (h : ∀ x ∈ s, ∃ z, f x = b + g z) : finrank 𝔽 V ≤ rk g + 4*L := by
  have hh : ((s.image f).card:ℝ) ≤ 2^rk g := by exact_mod_cast range_cap g b f h
  have H : 1/(2:ℝ)^(3*L) ≤ (2:ℝ)^(rk g + L)/2^finrank 𝔽 V := by
    refine hs.trans ?_
    calc
      wt p s = ∑ z ∈ s.image f, wt p (s.filter fun x => f x = z) := by
        simp only [wt,sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun x hx => by simp [mem_image_of_mem f hx]
      _ ≤ ∑ _ ∈ s.image f, 2^L/(2:ℝ)^finrank 𝔽 V := by
        refine sum_le_sum fun z _ => le_trans (up hp ?_) (light z)
        exact filter_subset_filter _ (subset_univ _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,pow_add,mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hh (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add] at H
  have step := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp H
  omega

private theorem charge_floor (hT : 1 ≤ T) (hm : finrank 𝔽 V ≤ T*L) :
    1/(2:ℝ)^(3*L) ≤ (2:ℝ)^(-(1/(20*(T:ℝ))*finrank 𝔽 (V × V))) *
      (1/2^(2*L)) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have h : (1/(20*(T:ℝ)))*finrank 𝔽 (V × V) ≤ L := by
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 20*(T:ℝ))]
    rw [Module.finrank_prod]
    exact_mod_cast (show finrank 𝔽 V + finrank 𝔽 V ≤ 20*T*L by
      rw [mul_assoc]; omega)
  rw [one_div,one_div ((2:ℝ)^(2*L)),← Real.rpow_natCast,← Real.rpow_natCast (2:ℝ) (2*L),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  push_cast
  linarith

/-- On a retained piece both data labels factor as affine maps of a
    common spread label. The first projection loses at most `4L` dimensions. -/
structure Chamber (p : X → ℝ) (a : X → U) (f f' : X → V)
    (L T : ℕ) (u : Finset X) where
  /-- Common address of all points in the retained piece. -/
  addr : U
  /-- Bit length of the shared label parametrizing both data vectors. -/
  j : ℕ
  /-- Linear part recovering `f` on the piece, with `finrank 𝔽 V ≤ rk g + 4 * L`. -/
  g : Word j →ₗ[𝔽] V
  /-- Linear part recovering `f'` from the same label as `f`. -/
  b : Word j →ₗ[𝔽] V
  /-- Offset in the reconstruction `f x = t + g (z x)`. -/
  t : V
  /-- Offset in the reconstruction `f' x = t' + b (z x)`. -/
  t' : V
  /-- Shared label whose conditional distribution on the piece satisfies the spread bound. -/
  z : X → Word j
  constant : ∀ x ∈ u, a x = addr
  labels : ∀ x ∈ u, f x = t + g (z x) ∧ f' x = t' + b (z x)
  spread : Spread (cond p u) z (1/(20*(T:ℝ)))
  rank : finrank 𝔽 V ≤ rk g + 4*L

theorem chamber_selection (hp : ∀ x, 0 ≤ p x) (a : X → U) (f f' : X → V)
    (hu : Fintype.card U ≤ 2^L) (hT : 1 ≤ T) (hm : finrank 𝔽 V ≤ T*L)
    (light : ∀ v, wt p (univ.filter fun x => f x = v) ≤ 2^L/(2:ℝ)^finrank 𝔽 V) :
    Nonempty (Selection p (1/(2:ℝ)^L) (fun s => Nonempty (Chamber p a f f' L T s))) := by
  apply select_parts
  intro s hs
  obtain ⟨d, hd⟩ := at_address a hu hs
  let E := (Module.finBasis 𝔽 (V × V)).equivFun
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  obtain ⟨u,hsub,hw,j,_,D,_,c,z,he,hsp⟩ := piece (fun x => E (f x,f' x))
    le_rfl (by positivity : (0:ℝ) < 1/(20*T)) hp (lt_of_lt_of_le (by positivity) hd)
  have floor := (charge_floor hT hm).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans hw)
  let g := (LinearMap.fst 𝔽 V V).comp (E.symm.toLinearMap.comp D)
  let b := (LinearMap.snd 𝔽 V V).comp (E.symm.toLinearMap.comp D)
  have h (x : X) (hx : x ∈ u) :
      f x = (E.symm c).1 + g (z x) ∧ f' x = (E.symm c).2 + b (z x) := by
    have e := congrArg E.symm (he x hx)
    rw [E.symm_apply_apply,map_add] at e
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  refine ⟨u,hsub.trans (filter_subset _ _),lt_of_lt_of_le (by positivity) floor,⟨d,j,g,b,
    (E.symm c).1,(E.symm c).2,z,fun x hx => (mem_filter.mp (hsub hx)).2,h,hsp,?_⟩⟩
  exact enough_rank hp f light floor g (E.symm c).1 (fun x hx => ⟨z x,(h x hx).1⟩)

end PolylogExtractors.Amplify

end

/-! # Restricting the cross term to two graphs -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
local notation "𝔽" => ZMod 2

variable {V L R : Type} [AddCommGroup V] [Module 𝔽 V]
  [AddCommGroup L] [Module 𝔽 L] [AddCommGroup R] [Module 𝔽 R]

/-- Choose a linear lift of the good projection on its image. -/
@[expose] def graphSection (g : L →ₗ[𝔽] V) : range g →ₗ[𝔽] L :=
  (g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict).choose

theorem graphSection_apply (g : L →ₗ[𝔽] V) (x : range g) : g (graphSection g x) = x := by
  have h : g.rangeRestrict.comp (graphSection g) = LinearMap.id :=
    (g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h x)

/-- Extend the other projection along this section to the whole block space. -/
@[expose] def extension (g b : L →ₗ[𝔽] V) : V →ₗ[𝔽] V :=
  (b.comp (graphSection g)).exists_extend.choose

theorem extension_apply (g b : L →ₗ[𝔽] V) (x : range g) :
    extension g b x = b (graphSection g x) :=
  LinearMap.congr_fun (b.comp (graphSection g)).exists_extend.choose_spec x

/-- Move the left graph map across the pairing given by J. -/
@[expose] def graphAdjoint (J : V ≃ₗ[𝔽] Dual 𝔽 V) (g b : L →ₗ[𝔽] V) : V →ₗ[𝔽] V :=
  J.symm.toLinearMap.comp ((extension g b).dualMap.comp J.toLinearMap)

theorem graphAdjoint_apply (J : V ≃ₗ[𝔽] Dual 𝔽 V) (g b : L →ₗ[𝔽] V) (v u : V) :
    J (graphAdjoint J g b v) u = J v (extension g b u) := by
  change J (J.symm ((extension g b).dualMap (J v))) u = _
  rw [J.apply_symm_apply, dualMap_apply]

variable [FiniteDimensional 𝔽 V]

/-- Sylvester's rank inequality on the intermediate space. -/
theorem rk_comp_lower (f : V →ₗ[𝔽] L) (g : R →ₗ[𝔽] V) :
    rk f + rk g ≤ rk (f.comp g) + finrank 𝔽 V := by
  have h := Six.left_eq f (range g)
  have hk := Submodule.finrank_mono (inf_le_right : range g ⊓ ker f ≤ ker f)
  have hf := f.finrank_range_add_finrank_ker
  unfold rk
  rw [range_comp]
  omega

/-- Restriction in each argument costs at most its codimension. -/
theorem rk_restrict_pair (J : V ≃ₗ[𝔽] Dual 𝔽 V) (A : V →ₗ[𝔽] V)
    (S T : Submodule 𝔽 V) {m n : ℕ}
    (hS : finrank 𝔽 V ≤ finrank 𝔽 S + m) (hT : finrank 𝔽 V ≤ finrank 𝔽 T + n) :
    rk A ≤ rk (S.subtype.dualMap.comp (J.toLinearMap.comp (A.comp T.subtype))) + m + n := by
  have col := rk_comp_lower A T.subtype
  have row := rk_comp_lower S.subtype.dualMap (J.toLinearMap.comp (A.comp T.subtype))
  have ht : rk T.subtype = finrank 𝔽 T := finrank_range_of_inj T.subtype_injective
  have hs : rk S.subtype.dualMap = finrank 𝔽 S :=
    (finrank_range_dualMap_eq_finrank_range S.subtype).trans
      (finrank_range_of_inj S.subtype_injective)
  rw [ht] at col
  rw [hs, rk_comp_inj _ (f := J.toLinearMap) J.injective, ← J.finrank_eq] at row
  omega

variable [FiniteDimensional 𝔽 L] [FiniteDimensional 𝔽 R]

/-- On the two graphs the discrepancy is exactly the restricted cross term.
The two missing sets of directions cost at most 8d in total. -/
theorem graph_rank (J : V ≃ₗ[𝔽] Dual 𝔽 V) (g b : L →ₗ[𝔽] V) (g' b' : R →ₗ[𝔽] V)
    (DG DB : V →ₗ[𝔽] V) (C : R →ₗ[𝔽] Dual 𝔽 L) {d : ℕ}
    (hg : finrank 𝔽 V ≤ rk g + 4 * d) (hg' : finrank 𝔽 V ≤ rk g' + 4 * d)
    (hC : ∀ y x, C y x = J (DG (g' y)) (g x) + J (DB (b' y)) (b x)) (hr : rk C ≤ d) :
    rk ((graphAdjoint J g b).comp (DB.comp (extension g' b')) - DG) ≤ 9 * d := by
  let A := (graphAdjoint J g b).comp (DB.comp (extension g' b')) - DG
  have eq : (range g).subtype.dualMap.comp (J.toLinearMap.comp (A.comp (range g').subtype)) =
      (graphSection g).dualMap.comp (C.comp (graphSection g')) := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    change J (graphAdjoint J g b (DB (extension g' b' y)) - DG y) x =
      C (graphSection g' y) (graphSection g x)
    rw [hC, graphSection_apply, graphSection_apply, ← extension_apply, ← extension_apply,
      map_sub, LinearMap.sub_apply, graphAdjoint_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two,
      add_comm]
  have h := rk_restrict_pair J A (range g) (range g') hg hg'
  rw [eq] at h
  refine h.trans ?_
  have bound := (rk_comp_right (graphSection g).dualMap (C.comp (graphSection g'))).trans
    ((rk_comp_left _ _).trans hr)
  omega

end PolylogExtractors.Amplify

end

/-! ## Rank and repair of binary block diagonal maps -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
local notation "𝔽" => ZMod 2

variable {ι E : Type} [AddCommGroup E] [Module 𝔽 E] [FiniteDimensional 𝔽 E]

/-- A change of rank at most r can increase the rank by at most r. -/
theorem rk_le_add_sub (A B : E →ₗ[𝔽] E) : rk B ≤ rk A + rk (A - B) := by
  have h := rk_sub A (A - B)
  rw [sub_sub_cancel] at h
  exact h

/-- Extend the inverse of a section of the image. The resulting automorphism
agrees with the original map on a space of dimension equal to its rank. -/
theorem repair_equiv (f : E →ₗ[𝔽] E) :
    ∃ U : E ≃ₗ[𝔽] E, rk f + rk (f - U.toLinearMap) = finrank 𝔽 E := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have h : Function.LeftInverse f.rangeRestrict s := LinearMap.congr_fun hs
  obtain ⟨U, hU⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofLeftInverse h).symm
  refine ⟨U, le_antisymm ?_ ?_⟩
  · have sub : range s ≤ ker (f - U.toLinearMap) := by
      intro x hx
      exact mem_ker.mpr (sub_eq_zero.mpr (hU ⟨x, hx⟩))
    have bound := Submodule.finrank_mono sub
    rw [finrank_range_of_inj (f := s) h.injective] at bound
    rw [add_comm]
    exact (Nat.add_le_add_left bound _).trans_eq (f - U.toLinearMap).finrank_range_add_finrank_ker
  · exact (finrank_range_of_inj (f := U.toLinearMap) U.injective).symm.trans_le
      (rk_le_add_sub f U.toLinearMap)

variable [Fintype ι]

/-- The image of a block diagonal map is the product of its block images. -/
theorem rk_diagonal (u : ι → E →ₗ[𝔽] E) :
    rk (diagonal u) = ∑ i, rk (u i) := by
  let p : (ι → E) →ₗ[𝔽] (∀ i, range (u i)) := piMap fun i => (u i).rangeRestrict
  let j : (∀ i, range (u i)) →ₗ[𝔽] (ι → E) := piMap fun i => (range (u i)).subtype
  have hp : Function.Surjective p := by
    intro y
    choose x hx using fun i => mem_range.mp (y i).property
    exact ⟨x, funext fun i => Subtype.ext (hx i)⟩
  have hj : Function.Injective j := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  change rk (j.comp p) = _
  rw [rk_comp_surj _ hp, rk, finrank_range_of_inj hj]
  exact finrank_pi_fintype 𝔽

/-- Repair all blocks at a total cost equal to the rank deficit. -/
theorem repair_diagonal (u : ι → E →ₗ[𝔽] E) :
    ∃ U : ι → E ≃ₗ[𝔽] E, rk (diagonal u) +
      rk (diagonal u - diagonal (fun i => (U i).toLinearMap)) = finrank 𝔽 (ι → E) := by
  choose U hU using fun i => repair_equiv (u i)
  refine ⟨U, ?_⟩
  change rk (diagonal u) + rk (diagonal fun i => u i - (U i).toLinearMap) = _
  rw [rk_diagonal, rk_diagonal, ← Finset.sum_add_distrib, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => hU i

end PolylogExtractors.Amplify

end

/-! ## A fixed left bridge for every incident edge -/

section

namespace PolylogExtractors.Amplify
open LinearMap Module Six
local notation "𝔽" => ZMod 2

variable {V L R : Type} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
  [AddCommGroup L] [Module 𝔽 L] [AddCommGroup R] [Module 𝔽 R]

/-- Invert a fixed repair of the adjoint, independently of the right piece
and of the two diagonal operators. -/
@[expose] def bridge (J : V ≃ₗ[𝔽] Dual 𝔽 V) (g b : L →ₗ[𝔽] V) : V ≃ₗ[𝔽] V :=
  (repair_equiv (graphAdjoint J g b)).choose.symm

/-- Proximity of T X to an invertible D bounds the rank deficit of T.
Repairing T at that cost at most doubles the original error. -/
theorem repair_side_rank (T X D : V →ₗ[𝔽] V) (U : V ≃ₗ[𝔽] V) {r : ℕ}
    (hU : rk T + rk (T - U.toLinearMap) = finrank 𝔽 V)
    (hD : Function.Bijective D) (h : rk (T.comp X - D) ≤ r) :
    rk (X - U.symm.toLinearMap.comp D) ≤ r + r := by
  have cost : rk (T - U.toLinearMap) ≤ r := by
    have full : rk D = finrank 𝔽 V := finrank_range_of_inj hD.1
    have deficit := rk_le_add_sub (T.comp X) D
    have upper := rk_comp_left T X
    omega
  have eq : U.toLinearMap.comp (X - U.symm.toLinearMap.comp D) =
      (T.comp X - D) - (T - U.toLinearMap).comp X := by
    rw [comp_sub, U.comp_symm_cancel_left, sub_comp, sub_sub_sub_cancel_left]
  rw [← rk_comp_inj _ (f := U.toLinearMap) U.injective, eq]
  exact (rk_sub _ _).trans (Nat.add_le_add h ((rk_comp_left _ _).trans cost))

/-- The side relation for one edge. The right graph map can be singular. -/
theorem side_rel [FiniteDimensional 𝔽 L] [FiniteDimensional 𝔽 R]
    (J : V ≃ₗ[𝔽] Dual 𝔽 V) (g b : L →ₗ[𝔽] V) (g' b' : R →ₗ[𝔽] V)
    (DG DB : V →ₗ[𝔽] V) (C : R →ₗ[𝔽] Dual 𝔽 L) {d : ℕ}
    (hg : finrank 𝔽 V ≤ rk g + 4 * d) (hg' : finrank 𝔽 V ≤ rk g' + 4 * d)
    (hDG : Function.Bijective DG)
    (hC : ∀ y x, C y x = J (DG (g' y)) (g x) + J (DB (b' y)) (b x)) (hr : rk C ≤ d) :
    rk (DB.comp (extension g' b') - (bridge J g b).toLinearMap.comp DG) ≤ 18 * d := by
  have h := graph_rank J g b g' b' DG DB C hg hg' hC hr
  exact (repair_side_rank _ _ _ _ (repair_equiv (graphAdjoint J g b)).choose_spec hDG h).trans_eq
    (by omega)

end PolylogExtractors.Amplify

end

/-! ## The character on two affine pieces -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Module Six
local notation "𝔽" => ZMod 2

theorem binary_abs (w : 𝔽) : |sign (w = 0)| = 1 := by
  unfold sign
  split <;> norm_num

theorem binary_mul (x y : 𝔽) :
    sign (x+y = 0) = sign (x = 0) * sign (y = 0) := (Bit.product x y).symm

variable {V : Type} [AddCommGroup V] [Module 𝔽 V]
  (J : V ≃ₗ[𝔽] Dual 𝔽 V) (G B : V →ₗ[𝔽] V)

/-- The two sums use the same identification of a block with its dual. -/
@[expose] def crossValue (x u y v : V) : 𝔽 := J (G y) x + J (B v) u

theorem cross_translate (x u y v x₀ u₀ y₀ v₀ : V) :
    crossValue J G B (x₀+x) (u₀+u) (y₀+y) (v₀+v) =
      crossValue J G B (x₀+x) (u₀+u) y₀ v₀ +
      crossValue J G B x₀ u₀ y v + crossValue J G B x u y v := by
  simp only [crossValue,map_add,LinearMap.add_apply]
  abel

namespace Chamber

variable {X Y U W : Type} [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {L T : ℕ} {s : Finset X} {t : Finset Y}
  {a : X → U} {b : Y → W} {f f' : X → V} {g g' : Y → V}
  (A : Chamber p a f f' L T s) (D : Chamber q b g g' L T t)

/-- The right coordinate is the argument of the map into the left dual. -/
@[expose] def form : Word D.j →ₗ[𝔽] Dual 𝔽 (Word A.j) :=
  A.g.dualMap.comp (J.toLinearMap.comp (G.comp D.g)) +
  A.b.dualMap.comp (J.toLinearMap.comp (B.comp D.b))

theorem form_apply (y : Word D.j) (x : Word A.j) :
    form J G B A D y x = J (G (D.g y)) (A.g x) + J (B (D.b y)) (A.b x) := rfl

theorem small_rank [FiniteDimensional 𝔽 V] (inv : Function.Bijective G)
    (low : rk (form J G B A D) ≤ L) :
    rk (B.comp (extension D.g D.b) - (bridge J A.g A.b).toLinearMap.comp G) ≤ 18*L :=
  side_rel J _ _ _ _ G B _ A.rank D.rank inv (form_apply J G B A D) low

omit [Fintype X] in
private theorem inner {x : X} (h : 0 < Boxes.cond p s x) : x ∈ s := by
  by_contra e
  simp [Boxes.cond,e] at h

theorem separated {M : X → Y → ℝ} {u : X → ℝ} {v : Y → ℝ}
    (hu : Weight u) (hv : Weight v)
    (hm : ∀ x y, a x = A.addr → b y = D.addr →
      M x y = u x * v y * sign (crossValue J G B (f x) (f' x) (g y) (g' y) = 0)) :
    ∃ (v' : Y → ℝ) (u' : X → ℝ), Weight v' ∧ Weight u' ∧
      ∀ y x, 0 < Boxes.cond q t y → 0 < Boxes.cond p s x →
      M x y = v' y * u' x * sign (form J G B A D (D.z y) (A.z x) = 0) := by
  refine ⟨fun y => v y * sign (crossValue J G B A.t A.t' (D.g (D.z y)) (D.b (D.z y)) = 0),
    fun x => u x * sign (crossValue J G B (A.t + A.g (A.z x)) (A.t' + A.b (A.z x)) D.t D.t' = 0),
    ?_,?_,?_⟩
  · intro y
    rw [abs_mul,binary_abs,mul_one]
    exact hv y
  · intro x
    rw [abs_mul,binary_abs,mul_one]
    exact hu x
  intro y x hy hx
  have hs := inner hx
  have ht := inner hy
  obtain ⟨h1,h2⟩ := A.labels x hs
  obtain ⟨h3,h4⟩ := D.labels y ht
  rw [hm x y (A.constant x hs) (D.constant y ht),h1,h2,h3,h4,cross_translate,
      binary_mul,binary_mul]
  have perm (a b c d e : ℝ) : a*b*(c*d*e) = b*d*(a*c)*e := by ring
  exact perm _ _ _ _ _

end Chamber

end PolylogExtractors.Amplify

end

/-! ## Summing the conditional scores -/

section

namespace PolylogExtractors.Amplify.Selection

open Classical Finset Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {Q : Finset X → Prop} {R : Finset Y → Prop} {δ : ℝ}

private theorem single (d : Selection p δ Q) (hp : ∀ x, 0 ≤ p x)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ x, p x * f x| ≤
      (∑ i : d.parts, d.mass i * |∑ x, cond p i.val x * f x|) + δ := by
  rw [d.total f]
  refine (abs_add_le _ _).trans
    (add_le_add ?_ ((real_cap p _ f hp (fun x _ => hf x)).trans d.small))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_pos (d.pos i)]

private theorem avg (hp : Source p 0) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ x, p x * f x| ≤ 1 := (real_cap p univ f hp.1 (fun x _ => hf x)).trans_eq hp.2.1

private theorem pair_avg (hp : Source p 0) (hq : Source q 0)
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) :
    |∑ x, ∑ y, p x * q y * f x y| ≤ 1 := by
  simp_rw [mul_assoc, ← mul_sum]
  exact avg hp _ fun x => avg hq _ (hf x)

variable (d : Selection p δ Q) (e : Selection q δ R) (hp : Source p 0) (hq : Source q 0)
  (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1)

include hp hq hf in
private theorem pieces :
    |∑ x, ∑ y, p x * q y * f x y| ≤
    (∑ i : d.parts, d.mass i * ((∑ j : e.parts, e.mass j *
      |∑ x, ∑ y, cond p i.val x * cond q j.val y * f x y|) + δ)) + δ := by
  have step := single d hp.1 (fun x => ∑ y, q y * f x y) fun x => avg hq _ (hf x)
  simp_rw [mul_assoc, ← mul_sum]
  refine step.trans (add_le_add_left ?_ _)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.pos i).le
  have pi := is_source hp.1 (d.pos i)
  have inner := single e hq.1 (fun y => ∑ x, cond p i.val x * f x y)
    fun y => avg pi _ (fun x => hf x y)
  have swap (w : Y → ℝ) :
      (∑ x, cond p i.val x * ∑ y, w y * f x y) =
      ∑ y, w y * ∑ x, cond p i.val x * f x y := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
  simp_rw [swap]
  exact inner

include hp hq hf in
theorem aggregate (E : d.parts → e.parts → Prop) {α β : ℝ} (ha : 0 ≤ α) (hd : 0 ≤ δ)
    (small : (∑ i : d.parts, ∑ j : e.parts, if E i j then d.mass i * e.mass j else 0) ≤ β)
    (large : ∀ i : d.parts, ∀ j : e.parts, ¬ E i j →
      |∑ x, ∑ y, cond p i.val x * cond q j.val y * f x y| ≤ α) :
    |∑ x, ∑ y, p x * q y * f x y| ≤ β + α + 2*δ := by
  refine (pieces d e hp hq f hf).trans ?_
  have sum (i : d.parts) :
      d.mass i * ((∑ j : e.parts, e.mass j *
        |∑ x, ∑ y, cond p i.val x * cond q j.val y * f x y|) + δ) ≤
      (∑ j : e.parts, if E i j then d.mass i * e.mass j else 0) + d.mass i * (α+δ) := by
    have hm := (d.pos i).le
    have s : (∑ j : e.parts, d.mass i * e.mass j * α) ≤ d.mass i * α := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm (e.sum_le hq)) ha
    rw [mul_add, mul_add (d.mass i) α, ← add_assoc]
    apply add_le_add_left
    refine le_trans ?_ (add_le_add_right s _)
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have m := mul_nonneg hm (e.pos j).le
    rw [← mul_assoc]
    by_cases h : E i j
    · rw [ite_eq_left h]
      exact (mul_le_of_le_one_right m (pair_avg (is_source hp.1 (d.pos i))
        (is_source hq.1 (e.pos j)) f hf)).trans (le_add_of_nonneg_right (mul_nonneg m ha))
    · rw [ite_eq_right h,zero_add]
      exact mul_le_mul_of_nonneg_left (large i j h) m
  refine le_trans (add_le_add_left (sum_le_sum fun i _ => sum i) δ) ?_
  rw [sum_add_distrib,← sum_mul]
  have h : (∑ i : d.parts, d.mass i) * (α+δ) ≤ α+δ :=
    mul_le_of_le_one_left (add_nonneg ha hd) (d.sum_le hp)
  exact (add_le_add_left (add_le_add small h) δ).trans_eq (by ring)

end PolylogExtractors.Amplify.Selection

end
