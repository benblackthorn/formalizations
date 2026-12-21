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

@[expose] def addresses (x : TagInput e f l h) : (Fin g → Word e) × (Fin g → Word e) :=
  (fun i => (x (G i)).1, fun i => (j i).elim 0 (fun t => (x t).1))

@[expose] def first (x : TagInput e f l h) : V (Fin g) K l :=
  fun i => data enc (x (G i)).2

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
  rest : Finset X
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
    common spread label. The first projection loses at most four units. -/
structure Chamber (p : X → ℝ) (a : X → U) (f f' : X → V)
    (L T : ℕ) (u : Finset X) where
  addr : U
  j : ℕ
  g : Word j →ₗ[𝔽] V
  b : Word j →ₗ[𝔽] V
  t : V
  t' : V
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
