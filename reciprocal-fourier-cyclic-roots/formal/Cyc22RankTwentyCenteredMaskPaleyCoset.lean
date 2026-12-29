module

public import Cyc22RankTwentyDisjointCenteredMoments
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.NumberTheory.LegendreSymbol.Basic

public section

/-! The translated five-key mask has exactly vanishing power sums in degrees 1 through 4, from
the preceding sign moment receiver. Evaluate Mathlib's Newton identities at its five labels: the
corresponding elementary symmetric functions vanish because 1,2,3,4 are nonzero in F_11. Vieta
makes the root polynomial X^5-c, with c nonzero by distinctness. A chosen key t in the mask
gives c=t^5; Euler's criterion then identifies its fibre as the nonzero square coset through t.
The literal original center is the first signed moment. Its sign is positive, and the whole
shifted sign word is read back on the same mask (not a sign word with a missing center). No
rank, Gauss, residue-plane construction, scalar scan, data, or build. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22Rank20_centeredMask_esymm_eq_zero
    (U : Finset (ZMod 11))
    (hPower : ∀ k : ℕ, 0 < k → k ≤ 4 → (∑ x ∈ U, x^k) = 0) :
    let s := (Finset.univ : Finset ↥U).val.map (fun x : ↥U => x.val)
    ∀ k : ℕ, 0 < k → k ≤ 4 → s.esymm k = 0 := by
  classical
  intro s k hkpos hk
  let ev : MvPolynomial (↥U) (ZMod 11) →ₐ[ZMod 11] ZMod 11 :=
    MvPolynomial.aeval (fun x : ↥U => x.val)
  have hPow (j : ℕ) (hjpos : 0 < j) (hj : j ≤ 4) :
      ev (MvPolynomial.psum (↥U) (ZMod 11) j) = 0 := calc
    _ = ∑ x : ↥U, x.val^j := by
      simp only [ev,MvPolynomial.psum,map_sum,map_pow,MvPolynomial.aeval_X]
    _ = ∑ x ∈ U, x^j := Finset.sum_coe_sort U (fun x => x^j)
    _ = 0 := hPower j hjpos hj
  let f (a : ℕ × ℕ) : MvPolynomial (↥U) (ZMod 11) :=
    (-1)^a.1 * MvPolynomial.esymm (↥U) (ZMod 11) a.1 *
      MvPolynomial.psum (↥U) (ZMod 11) a.2
  have hSum : ev (∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k), f a) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨hAnti,hLt⟩ := Finset.mem_filter.mp ha
    have hAdd : a.1+a.2=k := Finset.mem_antidiagonal.mp hAnti
    have hPos : 0 < a.2 := by omega
    have hLe : a.2 ≤ 4 := by omega
    simp only [f,map_mul,hPow a.2 hPos hLe,mul_zero]
  have hNewton := congrArg ev (MvPolynomial.mul_esymm_eq_sum (↥U) (ZMod 11) k)
  change ev ((k : MvPolynomial (↥U) (ZMod 11)) * MvPolynomial.esymm (↥U) (ZMod 11) k) =
    ev ((-1)^ (k+1) * (∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k), f a)) at hNewton
  have hZero : (k : ZMod 11) * ev (MvPolynomial.esymm (↥U) (ZMod 11) k) = 0 := by
    simpa only [map_mul,map_natCast,hSum,mul_zero] using hNewton
  have hk0 : (k : ZMod 11) ≠ 0 := by
    intro h
    have hd : 11 ∣ k := (ZMod.natCast_eq_zero_iff k 11).mp h
    have hLe : 11 ≤ k := Nat.le_of_dvd hkpos hd
    omega
  have hEval : ev (MvPolynomial.esymm (↥U) (ZMod 11) k) = s.esymm k :=
    MvPolynomial.aeval_esymm_eq_multiset_esymm (↥U) (ZMod 11) k (fun x : ↥U => x.val)
  exact hEval.symm.trans ((mul_eq_zero.mp hZero).resolve_left hk0)

/-- The actual centered finite mask is the entire fifth-power fibre
of a nonzero value; it is not only contained in a root set. -/
theorem c22Rank20_centeredMask_is_nonzero_fifthPower_fibre
    (U : Finset (ZMod 11)) (hCard : U.card = 5)
    (hPower : ∀ k : ℕ, 0 < k → k ≤ 4 → (∑ x ∈ U, x^k) = 0) :
    ∃ c : ZMod 11, c ≠ 0 ∧ ∀ x : ZMod 11, x ∈ U ↔ x^5 = c := by
  classical
  let s := (Finset.univ : Finset ↥U).val.map (fun x : ↥U => x.val)
  have hsCard : s.card = 5 := by
    simp only [s,Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_coe,hCard]
  have hS (j : ℕ) (hjpos : 0 < j) (hj : j ≤ 4) : s.esymm j = 0 :=
    c22Rank20_centeredMask_esymm_eq_zero U hPower j hjpos hj
  have hS0 : s.esymm 0 = 1 := by
    have h := MvPolynomial.aeval_esymm_eq_multiset_esymm (↥U) (ZMod 11) 0 (fun x : ↥U => x.val)
    rw [MvPolynomial.esymm_zero,map_one] at h
    exact h.symm
  let P : Polynomial (ZMod 11) := (s.map fun x => Polynomial.X - Polynomial.C x).prod
  let f (j : ℕ) : Polynomial (ZMod 11) :=
    (-1)^j * (Polynomial.C (s.esymm j) * Polynomial.X^(5-j))
  have hVieta : P = ∑ j ∈ Finset.range 6, f j := by
    simpa only [P,f,hsCard] using Multiset.prod_X_sub_X_eq_sum_esymm s
  have hSmall : ({0,5} : Finset ℕ) ⊆ Finset.range 6 := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_range.mpr (by decide)
    · obtain rfl := Finset.mem_singleton.mp hj
      exact Finset.mem_range.mpr (by decide)
  have hOnly : (∑ j ∈ Finset.range 6, f j) = f 0 + f 5 := by
    calc
      _ = ∑ j ∈ ({0,5} : Finset ℕ), f j := by
        symm
        apply Finset.sum_subset hSmall
        intro j hj hNot
        have hj6 : j < 6 := Finset.mem_range.mp hj
        have hj0 : j ≠ 0 := fun h => hNot (Finset.mem_insert.mpr (Or.inl h))
        have hj5 : j ≠ 5 := fun h =>
            hNot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        simp only [f,hS j (by omega) (by omega),map_zero,zero_mul,mul_zero]
      _ = _ := by simp
  have hPolynomial : P = Polynomial.X^5 - Polynomial.C (s.esymm 5) := by
    rw [hVieta,hOnly]
    simp only [f,hS0,map_one,pow_zero,one_mul,Nat.sub_zero,Nat.sub_self,mul_one]
    ring
  have hMem (x : ZMod 11) : x ∈ U ↔ x ∈ s := by
    constructor
    · intro h
      exact Multiset.mem_map.mpr ⟨⟨x,h⟩,Multiset.mem_attach _ _,rfl⟩
    · intro h
      obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp h
      exact y.property
  have hP : P ≠ 0 := (Polynomial.monic_multisetProd_X_sub_C s).ne_zero
  have hRoots : P.roots = s := Polynomial.roots_multiset_prod_X_sub_C s
  have hRoot (x : ZMod 11) : x ∈ U ↔ x^5 = s.esymm 5 := calc
    _ ↔ x ∈ s := hMem x
    _ ↔ x ∈ P.roots := by rw [hRoots]
    _ ↔ P.IsRoot x := Polynomial.mem_roots hP
    _ ↔ _ := by
      rw [hPolynomial,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero]
  refine ⟨s.esymm 5,?_,hRoot⟩
  intro hZero
  have hContained : U ⊆ ({0} : Finset (ZMod 11)) := by
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra hx0
    exact (pow_ne_zero 5 hx0) (((hRoot x).mp hx).trans hZero)
  have hLe := Finset.card_le_card hContained
  rw [hCard,Finset.card_singleton] at hLe
  omega

/-- Paley coset in the literal multiplicative sense: x is not zero
and x/t is a square. The fifth-power equality is also exposed. -/
theorem c22Rank20_centeredMask_is_square_coset
    (U : Finset (ZMod 11)) (hCard : U.card = 5)
    (hPower : ∀ k : ℕ, 0 < k → k ≤ 4 → (∑ x ∈ U, x^k) = 0) :
    ∃ t : ZMod 11, t ≠ 0 ∧
      (∀ x : ZMod 11, x ∈ U ↔ x^5 = t^5) ∧
      (∀ x : ZMod 11, x ∈ U ↔ x ≠ 0 ∧ IsSquare (x/t)) := by
  obtain ⟨c,hc,hFibre⟩ := c22Rank20_centeredMask_is_nonzero_fifthPower_fibre U hCard hPower
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < U.card from by rw [hCard]; decide)
  have hT := (hFibre t).mp ht
  have ht5 : t^5 ≠ 0 := fun h => hc (hT.symm.trans h)
  have ht0 : t ≠ 0 := fun h => ht5 (by simp [h])
  have hRoot (x : ZMod 11) : x ∈ U ↔ x^5 = t^5 := by rw [hFibre x,hT]
  refine ⟨t,ht0,hRoot,?_⟩
  intro x
  constructor
  · intro hx
    have hEq := (hRoot x).mp hx
    have hx0 : x ≠ 0 := fun h => ht5
        (by simpa only [h,zero_pow (by decide : (5 : ℕ) ≠ 0)] using hEq.symm)
    refine ⟨hx0,(ZMod.euler_criterion 11 (div_ne_zero hx0 ht0)).mpr ?_⟩
    change (x/t)^5 = 1
    rw [div_pow,hEq,div_self ht5]
  · rintro ⟨hx0,hSquare⟩
    have hDiv : (x/t)^5 = 1 := (ZMod.euler_criterion 11 (div_ne_zero hx0 ht0)).mp hSquare
    rw [div_pow] at hDiv
    have hMul := congrArg (fun y : ZMod 11 => y*t^5) hDiv
    exact (hRoot x).mpr (by simpa only [div_mul_cancel₀ _ ht5,one_mul] using hMul)

/-- Exact centered coset and the unchanged pointwise sign word. In
particular the center remains a real retained (positive-sign) key,
not a missing coordinate. -/
theorem c22Rank20_disjointMinusWord_translated_is_square_coset
    (T : Finset (ZMod 11)) (hCard : T.card = 5) :
    let m := c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord T)
    let theta := m 1
    let U := T.image (fun x => x-theta)
    (m 2 = theta^2 ∧ m 3 = theta^3 ∧ m 4 = theta^4) →
    ∃ t : ZMod 11, t ≠ 0 ∧
      (∀ x : ZMod 11, x ∈ U ↔ x^5 = t^5) ∧
      (∀ x : ZMod 11, x ∈ U ↔ x ≠ 0 ∧ IsSquare (x/t)) ∧
      (∀ x : ZMod 11, c22Rank20DisjointMinusWord T (x+theta) = c22Rank20DisjointMinusWord U x) ∧
      c22Rank20DisjointMinusWord T theta = 1 := by
  intro m theta U hGeom
  obtain ⟨hU,hPow⟩ := c22Rank20_disjointMinusWord_centered_powerSums T hCard hGeom
  obtain ⟨t,ht,hRoot,hSquare⟩ := c22Rank20_centeredMask_is_square_coset U hU hPow
  have hTranslate (x : ZMod 11) : x+theta ∈ T ↔ x ∈ U := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨x+theta,h,add_sub_cancel_right x theta⟩
    · intro h
      obtain ⟨y,hy,hEq⟩ := Finset.mem_image.mp h
      have he : y = x+theta := calc
        y = y-theta+theta := (sub_add_cancel _ _).symm
        _ = x+theta := congrArg (fun z : ZMod 11 => z+theta) hEq
      simpa only [he] using hy
  refine ⟨t,ht,hRoot,hSquare,?_,?_⟩
  · intro x
    simp only [c22Rank20DisjointMinusWord,hTranslate x]
  · have hNot : theta ∉ T := by
      intro h
      have hU0 : (0 : ZMod 11) ∈ U := Finset.mem_image.mpr ⟨theta,h,sub_self theta⟩
      exact ((hSquare 0).mp hU0).1 rfl
    simp only [c22Rank20DisjointMinusWord,ite_eq_right hNot]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
