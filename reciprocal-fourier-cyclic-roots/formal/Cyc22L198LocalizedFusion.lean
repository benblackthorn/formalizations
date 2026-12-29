module

public import Cyc22L198RepresentedEquiv
public import Cyc22L198TestRechart
public import Cyc22L198UnitOpenDescent

import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace RF.CyclicRootRoles.At22
open scoped BigOperators Classical
open CompareAtlas
noncomputable section
variable {A : Type} [CommRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private theorem unit_of_inverse (s t : A) (h : s * t = 1) : IsUnit s :=
  ⟨⟨s, t, h, by simpa only [mul_comm t s] using h⟩, rfl⟩

omit [Algebra ℂ A] in
private theorem inverse_unique (s t : A) (h : s * t = 1) : Ring.inverse s = t := by
  have hu : IsUnit s := unit_of_inverse s t h
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hu, h]

private theorem inverse_map {B : Type} [CommRing B] [Algebra ℂ B]
    (k : A →ₐ[ℂ] B) (s : A) (hs : IsUnit s) :
    k (Ring.inverse s) = Ring.inverse (k s) := by
  symm
  apply inverse_unique
  rw [← map_mul, Ring.mul_inverse_cancel _ hs, map_one]

private abbrev GraphTest (h : Weight) (i : G) (m : Mark) (e : ℂ) :=
  {F : Ambient →ₐ[ℂ] A //
    FixedGraphIdeal h i m e ≤ RingHom.ker F.toRingHom ∧ IsUnit (F (gVar * position 0))}

private abbrev CriticalTest (w : Weight) (i : G) :=
  {F : Chart →ₐ[ℂ] A // criticalIdeal w ≤ RingHom.ker F.toRingHom ∧ IsUnit (F (xVar i))}

private theorem graph_read {h : Weight} {i : G} {m : Mark} {e : ℂ}
    (F : GraphTest (A := A) h i m e) :
    F.val epsVar = algebraMap ℂ A e ∧ F.val (position i) = 1 ∧
    F.val (reciprocal m) = 1 ∧
    (∀ j, value (fun k => F.val (position k)) j * F.val (reciprocal j) =
      F.val gVar * algebraMap ℂ A (perturb h e j)) ∧
    ∀ k, gradient (fun j => F.val (reciprocal j)) k = 0 := by
  have raw : graphIdeal h i m ≤ RingHom.ker F.val.toRingHom := by
    intro p hp
    apply F.property.1
    have hs : p ∈ graphClosure h i m := by
      apply Ideal.subset_span
      exact ⟨0, by simpa only [pow_zero, one_mul] using hp⟩
    exact (le_sup_left : graphClosure h i m ≤ FixedGraphIdeal h i m e) hs
  have eps : F.val epsVar = algebraMap ℂ A e := by
    apply sub_eq_zero.mp
    have hm : epsVar - MvPolynomial.C e ∈ FixedGraphIdeal h i m e :=
      (le_sup_right : Ideal.span {epsVar - MvPolynomial.C e} ≤
        FixedGraphIdeal h i m e) (Ideal.subset_span rfl)
    simpa only [map_sub, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      using (show F.val _ = 0 from RingHom.mem_ker.mp (F.property.1 hm))
  have form_eq (j : Mark) :
      F.val (movingForm j) = value (fun k => F.val (position k)) j := by
    simp only [movingForm, value, map_sum, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  have w_eq (j : Mark) : F.val (movingWeight h j) = algebraMap ℂ A (perturb h e j) := by
    simp only [movingWeight, perturb, map_add, map_mul, MvPolynomial.C_eq_algebraMap,
      AlgHom.commutes, eps]
  refine ⟨eps, ?_, ?_, ?_, ?_⟩
  · have t := raw (Ideal.subset_span (Or.inl rfl) :
      position i - 1 ∈ graphIdeal h i m)
    exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using
        (show F.val _ = 0 from RingHom.mem_ker.mp t))
  · have t := raw (Ideal.subset_span (Or.inr (Or.inl rfl)) :
      reciprocal m - 1 ∈ graphIdeal h i m)
    exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using
        (show F.val _ = 0 from RingHom.mem_ker.mp t))
  · intro j
    have t := raw (Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))) :
      movingForm j * reciprocal j - gVar * movingWeight h j ∈ graphIdeal h i m)
    exact sub_eq_zero.mp (by
      simpa only [map_sub, map_mul, form_eq, w_eq] using
        (show F.val _ = 0 from RingHom.mem_ker.mp t))
  · intro k
    have t := raw (Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))) :
      (∑ j : Mark, MvPolynomial.C (coefficient j k) * reciprocal j) ∈ graphIdeal h i m)
    simpa only [gradient, map_sum, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
      using (show F.val _ = 0 from RingHom.mem_ker.mp t)

private theorem graph_write (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (x : G → A) (c : Mark → A) (g : A) (hg : IsUnit g)
    (xi : x i = 1) (cm : c m = 1)
    (prod : ∀ j, value x j * c j = g * algebraMap ℂ A (perturb h e j))
    (row : ∀ k, gradient c k = 0) :
    FixedGraphIdeal h i m e ≤ RingHom.ker (MvPolynomial.aeval (fun l : MovingSlot => match l with
      | none => algebraMap ℂ A e
      | some none => g
      | some (some (.inl k)) => x k
      | some (some (.inr j)) => c j)).toRingHom := by
  let y : MovingSlot → A
    | none => algebraMap ℂ A e
    | some none => g
    | some (some (.inl k)) => x k
    | some (some (.inr j)) => c j
  let F : Ambient →ₐ[ℂ] A := MvPolynomial.aeval y
  have form_eq (j : Mark) : F (movingForm j) = value x j := by
    simp only [F, movingForm, value, map_sum, map_mul, MvPolynomial.aeval_C,
      position, MvPolynomial.aeval_X, y]
  have w_eq (j : Mark) : F (movingWeight h j) = algebraMap ℂ A (perturb h e j) := by
    simp only [F, movingWeight, epsVar, perturb, map_add, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, y]
  have raw : graphIdeal h i m ≤ RingHom.ker F.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    change F p = 0
    rcases hp with q | q | ⟨j, q⟩ | ⟨k, q⟩
    · simp only [q, map_sub, map_one, F, position, MvPolynomial.aeval_X, y, xi, sub_self]
    · simp only [q, map_sub, map_one, F, reciprocal, MvPolynomial.aeval_X, y, cm, sub_self]
    · rw [q, map_sub, map_mul, map_mul, form_eq, w_eq]
      simp only [F, reciprocal, gVar, MvPolynomial.aeval_X, y]
      exact sub_eq_zero.mpr (prod j)
    · rw [q]
      simpa only [F, map_sum, map_mul, MvPolynomial.aeval_C, reciprocal,
        MvPolynomial.aeval_X, y, gradient] using row k
  change FixedGraphIdeal h i m e ≤ RingHom.ker F.toRingHom
  apply sup_le
  · have eu : IsUnit (F epsVar) := by
      simpa only [F, epsVar, MvPolynomial.aeval_X, y] using
        ((isUnit_iff_ne_zero.mpr he).map (algebraMap ℂ A))
    have gu : IsUnit (F gVar) := by
      simpa only [F, gVar, MvPolynomial.aeval_X, y] using hg
    exact (graphClosure_le_ker_iff_of_units F.toRingHom h i m eu gu).2 raw
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change F (epsVar - MvPolynomial.C e) = 0
    simp only [F, map_sub, epsVar, MvPolynomial.aeval_X, MvPolynomial.aeval_C, y, sub_self]

private theorem graph_units {h : Weight} {i : G} {m : Mark} {e : ℂ}
    (F : GraphTest (A := A) h i m e) :
    IsUnit (F.val gVar) ∧ IsUnit (F.val (position 0)) := by
  have hu := F.property.2
  rw [map_mul] at hu
  exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩

private def forward (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (hw : ∀ j, perturb h e j ≠ 0) (F : GraphTest (A := A) h i m e) :
    CriticalTest (A := A) (perturb h e) i := by
  let w := perturb h e
  let x (k : G) := F.val (position k)
  let c (j : Mark) := F.val (reciprocal j)
  let g := F.val gVar
  let a := Ring.inverse (x 0)
  let b := Ring.inverse g
  let iw (j : Mark) := Ring.inverse (algebraMap ℂ A (w j))
  let u (k : G) := a * x k
  let v (j : Mark) := x 0 * b * iw j * c j
  have wi (j : Mark) : algebraMap ℂ A (w j) * iw j = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_iff_ne_zero.mpr (hw j)).map (algebraMap ℂ A))
  obtain ⟨_, xi, cm, prod, row⟩ := graph_read F
  obtain ⟨u0, ui, inv, grad, _, _, _⟩ := graph_test_rechart w i m x c g a b iw
    (Ring.mul_inverse_cancel _ (graph_units F).2)
    (Ring.mul_inverse_cancel _ (graph_units F).1) wi xi cm prod row
  refine ⟨MvPolynomial.aeval (Sum.elim u v), ?_, ?_⟩
  · rw [← chart_span w]
    apply Ideal.span_le.mpr
    apply (chart_rows w (Sum.elim u v)).2
    exact ⟨u0, inv, fun k _ => grad k⟩
  · change IsUnit (MvPolynomial.aeval (Sum.elim u v) (xVar i))
    rw [xVar, MvPolynomial.aeval_X]
    change IsUnit (u i)
    change u i = _ at ui
    rw [ui]
    exact unit_of_inverse a (x 0) (Ring.inverse_mul_cancel _ (graph_units F).2)

private def reverse (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : CriticalTest (A := A) (perturb h e) i) : GraphTest (A := A) h i m e := by
  let w := perturb h e
  let u (k : G) := F.val (xVar k)
  let v (j : Mark) := F.val (inverseVar j)
  let t := Ring.inverse (u i)
  let iw (j : Mark) := Ring.inverse (algebraMap ℂ A (w j))
  let x (k : G) := t * u k
  let g := t * value u m * iw m
  let b := u i * v m * algebraMap ℂ A (w m)
  let c (j : Mark) := g * algebraMap ℂ A (w j) * u i * v j
  have wi (j : Mark) : algebraMap ℂ A (w j) * iw j = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_iff_ne_zero.mpr (hw j)).map (algebraMap ℂ A))
  have eq : MvPolynomial.aeval (Sum.elim u v) = F.val := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    cases j <;> rfl
  have killed : ∀ p ∈ chartRows w, MvPolynomial.aeval (Sum.elim u v) p = 0 := by
    rw [eq]
    intro p hp
    exact F.property.1 (by rw [← chart_span w]; exact Ideal.subset_span hp)
  obtain ⟨u0, inv, partialRows⟩ := (chart_rows w (Sum.elim u v)).1 killed
  obtain ⟨xi, cm, gb, prod, row, _, _⟩ := critical_test_rechart w i m u v t iw
    bal u0 (Ring.inverse_mul_cancel _ F.property.2) wi inv partialRows
  have hg : IsUnit g := unit_of_inverse g b gb
  let y : MovingSlot → A
    | none => algebraMap ℂ A e
    | some none => g
    | some (some (.inl k)) => x k
    | some (some (.inr j)) => c j
  refine ⟨MvPolynomial.aeval y, graph_write h i m e he x c g hg xi cm prod row, ?_⟩
  rw [map_mul, gVar, position, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  change IsUnit (g * (t * u 0))
  change u 0 = 1 at u0
  rw [u0, mul_one]
  exact hg.mul (unit_of_inverse t (u i) (Ring.inverse_mul_cancel _ F.property.2))

private theorem forward_position (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (hw : ∀ j, perturb h e j ≠ 0) (F : GraphTest (A := A) h i m e) (k : G) :
    (forward h i m e hw F).val (xVar k) =
      Ring.inverse (F.val (position 0)) * F.val (position k) := by
  simp only [forward, xVar, MvPolynomial.aeval_X, Sum.elim_inl]

private theorem forward_reciprocal (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (hw : ∀ j, perturb h e j ≠ 0) (F : GraphTest (A := A) h i m e) (j : Mark) :
    (forward h i m e hw F).val (inverseVar j) =
      F.val (position 0) * Ring.inverse (F.val gVar) *
        Ring.inverse (algebraMap ℂ A (perturb h e j)) * F.val (reciprocal j) := by
  simp only [forward, inverseVar, MvPolynomial.aeval_X, Sum.elim_inr]

private theorem reverse_eps (h : Weight) (i : G) (m : Mark) (e : ℂ) (he : e ≠ 0)
    (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : CriticalTest (A := A) (perturb h e) i) :
    (reverse h i m e he bal hw F).val epsVar = algebraMap ℂ A e := by
  simp only [reverse, epsVar, MvPolynomial.aeval_X]

private theorem reverse_g (h : Weight) (i : G) (m : Mark) (e : ℂ) (he : e ≠ 0)
    (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : CriticalTest (A := A) (perturb h e) i) :
    (reverse h i m e he bal hw F).val gVar =
      Ring.inverse (F.val (xVar i)) * value (fun k => F.val (xVar k)) m *
        Ring.inverse (algebraMap ℂ A (perturb h e m)) := by
  simp only [reverse, gVar, MvPolynomial.aeval_X]

private theorem reverse_position (h : Weight) (i : G) (m : Mark) (e : ℂ) (he : e ≠ 0)
    (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : CriticalTest (A := A) (perturb h e) i) (k : G) :
    (reverse h i m e he bal hw F).val (position k) =
      Ring.inverse (F.val (xVar i)) * F.val (xVar k) := by
  simp only [reverse, position, MvPolynomial.aeval_X]

private theorem reverse_reciprocal (h : Weight) (i : G) (m : Mark) (e : ℂ) (he : e ≠ 0)
    (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : CriticalTest (A := A) (perturb h e) i) (j : Mark) :
    (reverse h i m e he bal hw F).val (reciprocal j) =
      (reverse h i m e he bal hw F).val gVar *
        algebraMap ℂ A (perturb h e j) * F.val (xVar i) * F.val (inverseVar j) := by
  simp only [reverse, reciprocal, gVar, MvPolynomial.aeval_X]

private theorem critical_read {w : Weight} {i : G} (F : CriticalTest (A := A) w i) :
    F.val (xVar 0) = 1 ∧
      (∀ j, value (fun k => F.val (xVar k)) j * F.val (inverseVar j) = 1) ∧
      ∀ k, k ≠ 0 → gradient (weightBy w (fun j => F.val (inverseVar j))) k = 0 := by
  let y : Slot → A := Sum.elim (fun k => F.val (xVar k)) (fun j => F.val (inverseVar j))
  have eq : MvPolynomial.aeval y = F.val := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    cases j <;> rfl
  apply (chart_rows w y).1
  rw [eq]
  intro p hp
  exact F.property.1 (by rw [← chart_span w]; exact Ideal.subset_span hp)

private def testEquiv (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0) :
    GraphTest (A := A) h i m e ≃ CriticalTest (A := A) (perturb h e) i := by
  let w := perturb h e
  let iw (j : Mark) := Ring.inverse (algebraMap ℂ A (w j))
  have wi (j : Mark) : algebraMap ℂ A (w j) * iw j = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_iff_ne_zero.mpr (hw j)).map (algebraMap ℂ A))
  refine
    { toFun := forward h i m e hw
      invFun := reverse h i m e he bal hw
      left_inv := ?_
      right_inv := ?_ }
  · intro F
    let K := forward h i m e hw F
    let L := reverse h i m e he bal hw K
    let x (k : G) := F.val (position k)
    let c (j : Mark) := F.val (reciprocal j)
    let g := F.val gVar
    let a := Ring.inverse (x 0)
    let b := Ring.inverse g
    let u (k : G) := a * x k
    let v (j : Mark) := x 0 * b * iw j * c j
    have ku : (fun k => K.val (xVar k)) = u :=
      funext (forward_position h i m e hw F)
    have kv : (fun j => K.val (inverseVar j)) = v :=
      funext (forward_reciprocal h i m e hw F)
    obtain ⟨eps, xi, cm, prod, row⟩ := graph_read F
    have ax := Ring.mul_inverse_cancel _ (graph_units F).2
    obtain ⟨_, ui, _, _, gm, xp, cp⟩ := graph_test_rechart w i m x c g a b iw
      ax (Ring.mul_inverse_cancel _ (graph_units F).1) wi xi cm prod row
    have ti : Ring.inverse (K.val (xVar i)) = x 0 := by
      change u i = _ at ui
      rw [congrFun ku i, ui]
      exact inverse_unique _ _ (by simpa only [mul_comm] using ax)
    have lg : L.val gVar = g := by
      rw [reverse_g, ti, ku]
      exact gm
    apply Subtype.ext
    apply MvPolynomial.algHom_ext
    intro j
    change L.val (MvPolynomial.X j) = F.val (MvPolynomial.X j)
    rcases j with _ | j
    · exact (reverse_eps h i m e he bal hw K).trans eps.symm
    rcases j with _ | j
    · exact lg
    rcases j with k | j
    · change L.val (position k) = x k
      rw [reverse_position, ti, congrFun ku k]
      exact xp k
    · change L.val (reciprocal j) = c j
      rw [reverse_reciprocal, lg, congrFun ku i, congrFun kv j]
      simpa only [gm] using cp j
  · intro F
    let K := reverse h i m e he bal hw F
    let L := forward h i m e hw K
    let u (k : G) := F.val (xVar k)
    let v (j : Mark) := F.val (inverseVar j)
    let t := Ring.inverse (u i)
    let x (k : G) := t * u k
    let g := t * value u m * iw m
    let b := u i * v m * algebraMap ℂ A (w m)
    let c (j : Mark) := g * algebraMap ℂ A (w j) * u i * v j
    have kg : K.val gVar = g := reverse_g h i m e he bal hw F
    have kx (k : G) : K.val (position k) = x k := reverse_position h i m e he bal hw F k
    have kc (j : Mark) : K.val (reciprocal j) = c j := by
      rw [reverse_reciprocal, kg]
    obtain ⟨u0, inv, partialRows⟩ := critical_read F
    have tu := Ring.inverse_mul_cancel _ F.property.2
    obtain ⟨_, _, gb, _, _, up, vp⟩ :=
      critical_test_rechart w i m u v t iw bal u0 tu wi inv partialRows
    have ax : Ring.inverse (K.val (position 0)) = u i := by
      rw [kx]
      apply inverse_unique
      change (t * u 0) * u i = 1
      change u 0 = 1 at u0
      rw [u0, mul_one]
      exact tu
    have bg : Ring.inverse (K.val gVar) = b := by rw [kg]; exact inverse_unique _ _ gb
    apply Subtype.ext
    apply MvPolynomial.algHom_ext
    intro j
    change L.val (MvPolynomial.X j) = F.val (MvPolynomial.X j)
    rcases j with k | j
    · change L.val (xVar k) = u k
      rw [forward_position, ax, kx]
      exact up k
    · change L.val (inverseVar j) = v j
      rw [forward_reciprocal, kx, bg, kc]
      exact vp j

/-- The actual equivalence on the two localized presentation readbacks. -/
def fixedOpenRead (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0) :
    (FixedGraphOpen h i m e →ₐ[ℂ] A) ≃
      (CriticalOverlap (perturb h e) i →ₐ[ℂ] A) :=
  (fixedGraphTestHom h i m e).trans
    ((testEquiv h i m e he bal hw).trans (criticalOverlapTestHom (perturb h e) i).symm)

theorem fixedOpenRead_natural (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    {B : Type} [CommRing B] [Algebra ℂ B] (k : A →ₐ[ℂ] B)
    (F : FixedGraphOpen h i m e →ₐ[ℂ] A) :
    fixedOpenRead h i m e he bal hw (k.comp F) =
      k.comp (fixedOpenRead h i m e he bal hw F) := by
  apply (criticalOverlapTestHom (perturb h e) i).injective
  let G := fixedGraphTestHom h i m e F
  let J := fixedGraphTestHom h i m e (k.comp F)
  let K := fixedOpenRead h i m e he bal hw F
  have read : criticalOverlapTestHom (perturb h e) i K = forward h i m e hw G := by
    exact (criticalOverlapTestHom (perturb h e) i).apply_symm_apply _
  have left : criticalOverlapTestHom (perturb h e) i
      (fixedOpenRead h i m e he bal hw (k.comp F)) = forward h i m e hw J := by
    exact (criticalOverlapTestHom (perturb h e) i).apply_symm_apply _
  rw [left]
  apply Subtype.ext
  apply MvPolynomial.algHom_ext
  intro j
  have map_read (p : Chart) :
      (criticalOverlapTestHom (perturb h e) i (k.comp K)).val p =
        k ((forward h i m e hw G).val p) := by
    rw [← read, criticalOverlapTestHom_read, criticalOverlapTestHom_read]
    rfl
  rw [map_read]
  rcases j with t | j
  · change (forward h i m e hw J).val (xVar t) =
      k ((forward h i m e hw G).val (xVar t))
    rw [forward_position, forward_position, map_mul, inverse_map k _ (graph_units G).2]
    simp only [G, J, fixedGraphTestHom_read, AlgHom.comp_apply]
  · change (forward h i m e hw J).val (inverseVar j) =
      k ((forward h i m e hw G).val (inverseVar j))
    have wi : IsUnit (algebraMap ℂ A (perturb h e j)) :=
      (isUnit_iff_ne_zero.mpr (hw j)).map (algebraMap ℂ A)
    rw [forward_reciprocal, forward_reciprocal, map_mul, map_mul, map_mul,
      inverse_map k _ (graph_units G).1, inverse_map k _ wi, k.commutes]
    simp only [G, J, fixedGraphTestHom_read, AlgHom.comp_apply]

/-- Same original e, i and mark m; finite lengths are not assumed. -/
def fixedMarkLocalizedAlgEquiv (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0) :
    FixedGraphOpen h i m e ≃ₐ[ℂ] CriticalOverlap (perturb h e) i :=
  fixedMarkedOpenEquiv h i m e (fun _ => fixedOpenRead h i m e he bal hw)
    (fun _ _ _ _ _ _ k F => fixedOpenRead_natural h i m e he bal hw k F)

/-- Evaluation at a graph point uses this very representing equivalence. -/
theorem fixedMarkLocalizedAlgEquiv_readback (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : FixedGraphOpen h i m e →ₐ[ℂ] A) :
    F.comp (fixedMarkLocalizedAlgEquiv h i m e he bal hw).symm.toAlgHom =
      fixedOpenRead h i m e he bal hw F := by
  unfold fixedMarkLocalizedAlgEquiv
  apply fixedMarkedOpenEquiv_read

/-- The original position is reanchored at the original coordinate zero. -/
theorem fixedMarkLocalizedAlgEquiv_position (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (he : e ≠ 0) (bal : balanced (perturb h e)) (hw : ∀ j, perturb h e j ≠ 0)
    (F : FixedGraphOpen h i m e →ₐ[ℂ] A) (j : G) :
    (criticalOverlapTestHom (perturb h e) i
      (F.comp (fixedMarkLocalizedAlgEquiv h i m e he bal hw).symm.toAlgHom)).val (xVar j) =
      Ring.inverse ((fixedGraphTestHom h i m e F).val (position 0)) *
        (fixedGraphTestHom h i m e F).val (position j) := by
  rw [fixedMarkLocalizedAlgEquiv_readback h i m e he bal hw F]
  let G := fixedGraphTestHom h i m e F
  have read : criticalOverlapTestHom (perturb h e) i (fixedOpenRead h i m e he bal hw F) =
      forward h i m e hw G := by
    exact (criticalOverlapTestHom (perturb h e) i).apply_symm_apply _
  rw [read]
  exact forward_position h i m e hw G j

end
end RF.CyclicRootRoles.At22
