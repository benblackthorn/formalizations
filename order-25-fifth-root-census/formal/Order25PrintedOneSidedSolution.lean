module

public import Order25PrintedOneSidedStatement
import Order25TableABCProjectiveKernels
import Order25FifthProfileNormal
import Order25LinesFlat
import Order25LinesMoves
import Order25LinesChartGram
import Order25OverlapExponent
import Mathlib.Algebra.Field.ZMod

/-! Compute both projective translation kernels for the example with a single swap. -/

public section

noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData.OneSided

open GapData (F)
open GapPair.Projected.FourierRigidity (literalMoves)
open GapPair.Projected.FourierRigidity.TableProjective
  (Moves ProjectiveWord Word anchor movesEquiv)
open LegendrePairs.Order25.Lines
  (A Bands Chart Five Shift chart_cols chart_rows flat_of_extra normal_bands
    row_distinct shiftIndex standard)
open _root_.Order25.RowIncidence (Common dir)
open _root_.Order25.RowIncidence.Physical (Slide directions)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private def B : Chart := chart printedOneSidedDirections 0

private theorem physicalDigits : A B = printedOneSidedWord := by
  funext i j
  change i.2*j.1 + (0:F) + j.2*printedOneSidedDirections j.1 i.1 =
    i.2*j.1 + printedOneSidedDirections j.1 i.1*j.2 + 0
  ring

private theorem nonCommon : ¬ Common printedOneSidedDirections := by
  intro h
  obtain ⟨c, _, hc⟩ := h 1
  have d01 : dir printedOneSidedDirections 0 1 = -1 := by decide
  have d11 : dir printedOneSidedDirections 1 1 = 1 := by decide
  have d02 : dir printedOneSidedDirections 0 2 = 1 := by decide
  have d12 : dir printedOneSidedDirections 1 2 = 2 := by decide
  have h1 := hc 1
  have h2 := hc 2
  rw [d01, d11, mul_one] at h1
  rw [d02, d12, ← h1] at h2
  exact (show (1 : F) ≠ (-1)*2 by decide) h2

private theorem rowFive : Five B := by
  by_contra h
  obtain ⟨l, _, _, a, _, c, _, ha, hπ, _⟩ := flat_of_extra h
  change ∀ k s, printedOneSidedDirections k s = a k * l s + c k at hπ
  apply nonCommon
  intro k
  refine ⟨a 0 * (a k)⁻¹, mul_ne_zero (ha 0) (inv_ne_zero (ha k)), ?_⟩
  intro s
  simp only [dir, hπ]
  calc
    a 0*l s + c 0 - (a 0*l 0 + c 0) = a 0*(l s-l 0) := by ring
    _ = (a 0*((a k)⁻¹*a k))*(l s-l 0) := by rw [inv_mul_cancel₀ (ha k), mul_one]
    _ = _ := by ring

private theorem move_iff (X : Axis → Word) (hB : Bands X) (v : Word) :
    literalMoves (fun i => anchor (X i)) v ↔
      v (0,0) = 0 ∧ ∃ (R : Equiv.Perm Axis) (a : Word),
        ∀ i j, X (R i) j = X i j + v j + a i := by
  classical
  constructor
  · intro h
    choose f hf using h.1
    have word_inj : Function.Injective (fun i => anchor (X i)) := by
      intro i t e
      exact row_distinct (normal_bands hB) (congrFun e)
    have fi : Function.Injective f := by
      intro i t e
      apply word_inj
      funext j
      exact add_right_cancel ((hf i j).symm.trans
        ((congrArg (fun x => anchor (X x) j) e).trans (hf t j)))
    have fs : Function.Surjective f := by
      intro t
      obtain ⟨i, hi⟩ := h.2 t
      refine ⟨i, word_inj ?_⟩
      funext j
      exact (hf i j).trans (hi j).symm
    let R := Equiv.ofBijective f ⟨fi,fs⟩
    have hv : v (0,0) = 0 := by
      simpa only [anchor, sub_self, zero_add] using (hf (0,0) (0,0)).symm
    refine ⟨hv, R, fun i => X (R i) (0,0) - X i (0,0), ?_⟩
    intro i j
    have hj := hf i j
    change X (R i) j - X (R i) (0,0) = (X i j - X i (0,0)) + v j at hj
    calc
      X (R i) j = (X (R i) j - X (R i) (0,0)) + X (R i) (0,0) := by ring
      _ = ((X i j - X i (0,0)) + v j) + X (R i) (0,0) := by rw [hj]
      _ = _ := by ring
  · rintro ⟨hv, R, a, hR⟩
    have step (i j : Axis) : anchor (X (R i)) j = anchor (X i) j + v j := by
      unfold anchor
      rw [hR i j, hR i (0,0), hv]
      ring
    exact ⟨fun i => ⟨R i, step i⟩, fun t => ⟨R.symm t, fun j => by
      simpa only [Equiv.apply_symm_apply] using step (R.symm t) j⟩⟩

private def subtypeRead {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    {x // p x} ≃ {x // q x} where
  toFun x := ⟨x.val, (h x.val).mp x.property⟩
  invFun x := ⟨x.val, (h x.val).mpr x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem rowCard :
    Nat.card {q : ProjectiveWord // Moves (A B) q} = 5 := by
  refine (Nat.card_congr (movesEquiv (A B))).trans ?_
  have e : {v : Word // literalMoves (fun i => anchor (A B i)) v} ≃
      {v : Word // Shift B v} :=
    subtypeRead (move_iff (A B) (chart_rows B))
  rw [Nat.card_congr e, Nat.card_congr (shiftIndex rowFive), Nat.card_eq_fintype_card, ZMod.card]

private theorem columnMoves (v : Word) :
    literalMoves (fun i => anchor (fun j => A B j i)) v ↔ v = 0 := by
  constructor
  · intro h
    obtain ⟨hz, R, a, e⟩ := (move_iff (fun i j => A B j i) (chart_cols B) v).mp h
    funext i
    change v i = 0
    by_contra hi
    have s : Slide (A B) := ⟨R, v, a, hz, ⟨i, hi⟩, fun r t => e t r⟩
    exact nonCommon ((directions B).mp s)
  · rintro rfl
    exact ⟨fun i => ⟨i, fun _ => by simp⟩, fun i => ⟨i, fun _ => by simp⟩⟩

private theorem columnCard :
    Nat.card {q : ProjectiveWord // Moves (fun i j => A B j i) q} = 1 := by
  refine (Nat.card_congr (movesEquiv (fun i j => A B j i))).trans ?_
  have e : {v : Word // literalMoves (fun i => anchor (fun j => A B j i)) v} ≃
      {v : Word // v = 0} :=
    subtypeRead columnMoves
  let u : {v : Word // v = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, rfl⟩
      left_inv := fun x => Subtype.ext x.property.symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact (Nat.card_congr (e.trans u)).trans (Nat.card_unique (α := Unit))

theorem printedOneSidedRowKernel :
    Nat.card {q : ProjectiveWord // Moves printedOneSidedWord q} = 5 := by
  rw [← physicalDigits]
  exact rowCard

theorem printedOneSidedColumnKernel :
    Nat.card {q : ProjectiveWord // Moves (fun i j => printedOneSidedWord j i) q} = 1 := by
  rw [← physicalDigits]
  exact columnCard

/-- The two literal shear classes with slopes 0 and 1 are different on the original rows. -/
theorem printedOneSidedTwoRowShifts :
    ∃ x y : {q : ProjectiveWord // Moves printedOneSidedWord q}, x ≠ y := by
  rw [← physicalDigits]
  let p := movesEquiv (A B)
  have hs (c : F) : literalMoves (fun i => anchor (A B i)) (fun j => c*j.1) :=
    (move_iff (A B) (chart_rows B) (fun j => c*j.1)).mpr (standard B c)
  let x := p.symm ⟨fun j => (0:F)*j.1, hs 0⟩
  let y := p.symm ⟨fun j => (1:F)*j.1, hs 1⟩
  refine ⟨x, y, ?_⟩
  intro h
  have e := congrArg (fun t => (p t).val (1,0)) h
  have bad : (0 : F) = 1 := by
    simpa only [x, y, Equiv.apply_symm_apply, zero_mul, one_mul] using e
  exact zero_ne_one bad

/-- Native counts on the two actual ordered shores of the zero-offset board. -/
theorem printed_one_sided_native :
    butson (panel printedOneSidedDirections 0) ∧
      Nat.card {q : ProjectiveWord // Moves printedOneSidedWord q} = 5 ∧
      Nat.card {q : ProjectiveWord // Moves (fun i j => printedOneSidedWord j i) q} = 1 :=
  ⟨(all_panels printedOneSidedDirections 0).1,
    printedOneSidedRowKernel, printedOneSidedColumnKernel⟩

theorem printedOneSidedTranslation : printedOneSidedTranslationClaim := by
  obtain ⟨hb, hr, hc⟩ := printed_one_sided_native
  exact ⟨hb, Prod.ext hr hc, Prod.ext hc hr⟩

end LegendrePairs.Order25.FifthCensus.ProfileData.OneSided
end
