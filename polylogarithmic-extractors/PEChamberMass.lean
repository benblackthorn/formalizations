module

public import PEChamber

public section
noncomputable section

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
