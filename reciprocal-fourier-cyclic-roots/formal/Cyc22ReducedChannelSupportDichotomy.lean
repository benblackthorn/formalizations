module

public import Cyc22ReducedPrimePolynomialExteriorCount
public import Mathlib.Data.Fintype.Card

public section

/-! The k10 two-direction inequalities, conditional on degree membership for the two reduced
channels. If A and B are the original input slice supports, the common exterior and A-only
labels together form Bᶜ; the common exterior and B-only labels form Aᶜ. Thus one can count the
exterior zeros and the appropriate signed zeros in a single complement, without a second
cancellation by the exterior factor. Only one member of the joint reduction is assumed live. The
degree bounds of the two reduced words are separate hypotheses. No lattice saturation, reverse
Fourier transport, or actual rigidity is asserted. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- For u=a+b and v=a−b, the plus sign is off B and the minus sign
is off A. In particular these equations retain the common exterior. -/
@[expose] def C22ReducedChannelSigns (A B : Finset (ZMod 11))
    (u v : ZMod 11 → ZMod 11) : Prop :=
  (∀ x ∉ B, u x = v x) ∧ (∀ x ∉ A, u x = -v x)

/-- Equality of the two reduced channels up to a single global sign. -/
@[expose] def C22ReducedChannelsCoincident (u v : ZMod 11 → ZMod 11) : Prop :=
  (∀ x, u x = v x) ∨ (∀ x, u x = -v x)

private theorem c22_reduced_support_degree_floor (S : Finset (ZMod 11)) (e : ℕ)
    (he : 0 < e) (w : ZMod 11 → ZMod 11)
    (hSpace : C22InReducedPolynomialSpace (e - 1) w) (hLive : w ≠ 0)
    (hOff : ∀ x ∉ S, w x = 0) : 12 ≤ e + S.card := by
  have hS : S.card ≤ 11 := by
    simpa only [ZMod.card] using Finset.card_le_univ S
  have hCompl : (Sᶜ).card = 11 - S.card := by
    rw [Finset.card_compl,ZMod.card]
  exact (c22_reduced_nondead_channel_frequency_floor e S.card he hS w hSpace hLive
    (Sᶜ) hCompl (fun x hx => hOff x (Finset.mem_compl.mp hx))).2

theorem c22_eq_neg_self_zero (x : ZMod 11) (hx : x = -x) : x = 0 := by
  have hTwo : (2 : ZMod 11) * x = 0 := by
    rw [two_mul]
    calc
      x + x = -x + x := congrArg (fun y : ZMod 11 => y + x) hx
      _ = 0 := neg_add_cancel x
  exact (mul_eq_zero.mp hTwo).resolve_left (by decide)

/-- Coincidence up to a single global sign forces a degree bound on
one surviving shore using the smaller of the two frequency budgets. -/
theorem c22_reduced_rigid_support_bound (A B : Finset (ZMod 11)) (eU eV : ℕ)
    (heU : 0 < eU) (heV : 0 < eV) (u v : ZMod 11 → ZMod 11)
    (hU : C22InReducedPolynomialSpace (eU - 1) u)
    (hV : C22InReducedPolynomialSpace (eV - 1) v)
    (hSigns : C22ReducedChannelSigns A B u v) (hLive : u ≠ 0 ∨ v ≠ 0)
    (hRigid : C22ReducedChannelsCoincident u v) :
    min A.card B.card + 12 ≤ A.card + B.card + min eU eV := by
  have hZero (x : ZMod 11) : u x = 0 ↔ v x = 0 := by
    rcases hRigid with hEq | hNeg
    · rw [hEq x]
    · rw [hNeg x,neg_eq_zero]
  have hZeroWord : u = 0 ↔ v = 0 := by
    constructor
    · intro hu
      funext x
      exact (hZero x).mp (congrFun hu x)
    · intro hv
      funext x
      exact (hZero x).mpr (congrFun hv x)
  have hu : u ≠ 0 := hLive.elim (fun h => h) (fun hv hz => hv (hZeroWord.mp hz))
  have hv : v ≠ 0 := fun hz => hu (hZeroWord.mpr hz)
  have hFloor (S : Finset (ZMod 11)) (hOff : ∀ x ∉ S, u x = 0) :
      12 ≤ min eU eV + S.card := by
    have hLeft := c22_reduced_support_degree_floor S eU heU u hU hu hOff
    have hRight := c22_reduced_support_degree_floor S eV heV v hV hv
      (fun x hx => (hZero x).mp (hOff x hx))
    rcases le_total eU eV with h | h
    · simpa only [min_eq_left h] using hLeft
    · simpa only [min_eq_right h] using hRight
  rcases hRigid with hEq | hNeg
  · have hA (x : ZMod 11) (hx : x ∉ A) : u x = 0 :=
      c22_eq_neg_self_zero (u x) ((hSigns.2 x hx).trans
        (congrArg (fun y : ZMod 11 => -y) (hEq x).symm))
    have hf := hFloor A hA
    have hm : min A.card B.card ≤ B.card := min_le_right _ _
    omega
  · have hB (x : ZMod 11) (hx : x ∉ B) : u x = 0 :=
      c22_eq_neg_self_zero (u x) ((hNeg x).trans
        (congrArg (fun y : ZMod 11 => -y) (hSigns.1 x hx).symm))
    have hf := hFloor B hB
    have hm : min A.card B.card ≤ A.card := min_le_left _ _
    omega

/-- Outside the coincident branch both signed words are live. The
larger of the frequency budgets controls both complement root counts,
including the one for the smaller original time shore. -/
theorem c22_reduced_nonrigid_support_bound (A B : Finset (ZMod 11)) (eU eV : ℕ)
    (heU : 0 < eU) (u v : ZMod 11 → ZMod 11)
    (hU : C22InReducedPolynomialSpace (eU - 1) u)
    (hV : C22InReducedPolynomialSpace (eV - 1) v)
    (hSigns : C22ReducedChannelSigns A B u v)
    (hNot : ¬ C22ReducedChannelsCoincident u v) :
    min eU eV + 12 ≤ min A.card B.card + (eU + eV) := by
  have hPlusLive : (fun x => u x + v x) ≠ 0 := by
    intro h
    apply hNot
    right
    intro x
    have hx : u x + v x = 0 := congrFun h x
    calc
      u x = (u x + v x) - v x := by simp
      _ = -v x := by rw [hx,zero_sub]
  have hMinusLive : (fun x => u x - v x) ≠ 0 := by
    intro h
    exact hNot (Or.inl (fun x => sub_eq_zero.mp (congrFun h x)))
  obtain ⟨P,hP,hPu⟩ := hU
  obtain ⟨Q,hQ,hQv⟩ := hV
  let M := max eU eV
  have hUM : eU ≤ M := le_max_left _ _
  have hVM : eV ≤ M := le_max_right _ _
  have hM : 0 < M := lt_of_lt_of_le heU hUM
  have hP' : P.natDegree ≤ M - 1 := hP.trans (by omega)
  have hQ' : Q.natDegree ≤ M - 1 := hQ.trans (by omega)
  have hPlus : C22InReducedPolynomialSpace (M - 1) (fun x => u x + v x) :=
    ⟨P + Q,(Polynomial.natDegree_add_le P Q).trans (max_le hP' hQ'),
      fun x => by rw [Polynomial.eval_add,hPu x,hQv x]⟩
  have hMinus : C22InReducedPolynomialSpace (M - 1) (fun x => u x - v x) :=
    ⟨P - Q,(Polynomial.natDegree_sub_le P Q).trans (max_le hP' hQ'),
      fun x => by rw [Polynomial.eval_sub,hPu x,hQv x]⟩
  have hA := c22_reduced_support_degree_floor A M hM _ hPlus hPlusLive
    (fun x hx => by rw [hSigns.2 x hx,neg_add_cancel])
  have hB := c22_reduced_support_degree_floor B M hM _ hMinus hMinusLive
    (fun x hx => sub_eq_zero.mpr (hSigns.1 x hx))
  have hPair : min eU eV + M = eU + eV := by
    rcases le_total eU eV with h | h
    · simp only [M,min_eq_left h,max_eq_right h]
    · simp only [M,min_eq_right h,max_eq_left h,Nat.add_comm]
  have hSmall : 12 ≤ M + min A.card B.card := by
    rcases le_total A.card B.card with h | h
    · simpa only [min_eq_left h] using hA
    · simpa only [min_eq_right h] using hB
  omega

/-- Literal support-size form: s=|A|+|B|, r=min(|A|,|B|),
t=eU+eV, and e=min(eU,eV). -/
theorem c22_reduced_channel_support_dichotomy (A B : Finset (ZMod 11)) (eU eV : ℕ)
    (heU : 0 < eU) (heV : 0 < eV) (u v : ZMod 11 → ZMod 11)
    (hU : C22InReducedPolynomialSpace (eU - 1) u)
    (hV : C22InReducedPolynomialSpace (eV - 1) v)
    (hSigns : C22ReducedChannelSigns A B u v) (hLive : u ≠ 0 ∨ v ≠ 0) :
    (C22ReducedChannelsCoincident u v ∧
      min A.card B.card + 12 ≤ A.card + B.card + min eU eV) ∨
    (¬ C22ReducedChannelsCoincident u v ∧
      min eU eV + 12 ≤ min A.card B.card + (eU + eV)) := by
  classical
  by_cases h : C22ReducedChannelsCoincident u v
  · exact Or.inl ⟨h,c22_reduced_rigid_support_bound A B eU eV heU heV u v hU hV hSigns hLive h⟩
  · exact Or.inr ⟨h,c22_reduced_nonrigid_support_bound A B eU eV heU u v hU hV hSigns h⟩

/-- Once supplied in both orientations, the same choice of branch would
force s+t≥24. Reversal transport is not part of this lemma. -/
theorem c22_support_dichotomy_branches_opposite (s r t e : ℕ) (F R : Prop)
    (hTotal : s + t < 24)
    (hForward : (F ∧ r + 12 ≤ s + e) ∨ (¬ F ∧ e + 12 ≤ r + t))
    (hReverse : (R ∧ e + 12 ≤ t + r) ∨ (¬ R ∧ r + 12 ≤ e + s)) :
    (F ∧ ¬ R) ∨ (¬ F ∧ R) := by
  rcases hForward with ⟨hF, hFB⟩ | ⟨hF, hFB⟩ <;>
    rcases hReverse with ⟨hR, hRB⟩ | ⟨hR, hRB⟩
  · omega
  · exact Or.inl ⟨hF,hR⟩
  · exact Or.inr ⟨hF,hR⟩
  · omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
