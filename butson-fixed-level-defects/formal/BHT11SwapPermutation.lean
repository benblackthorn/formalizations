module

public import BHT11SwapDensityStatement
import BHMainPlantPhysical
import BHMainPlantRecovery
import BHP2ClosedGraph
import BHT1TensorGenerators

public section

noncomputable section
namespace BHT11SwapDensity
open BHMain.Plant (Vec Site Family unitLetter)
open BHMain.Plant.Fourier (Cell beam H)
open Butson.TensorScale
open Butson.SheetMeasure.Physical (Balanced)
open BHT1TensorStatement BHT1TensorStatement.Solution

variable {q : ℕ} {ζ : ℂ}

/-- Read the scalar inner coordinate as a one-coordinate vector. -/
private def vector (q : ℕ) : ZMod q ≃ Vec q Unit where
  toFun x _ := x
  invFun y := y ()
  left_inv _ := rfl
  right_inv _ := rfl

private def family (q : ℕ) : Family q Unit :=
  fun s => (vector q).permCongr (fibre s)

private def axis (q : ℕ) : (ZMod q × ZMod q) ≃ BHMain.Plant.Fourier.Axis q Unit :=
  (Equiv.refl _).prodCongr (vector q)

/-- The existing Fourier calculation keys each permutation by the column index. -/
private def cells (q : ℕ) : (ZMod q × ZMod q) × (ZMod q × ZMod q) ≃ Cell q Unit :=
  (Equiv.prodComm _ _).trans ((axis q).prodCongr (axis q))

/-- Transposition reverses the sign convention for the first frequency. -/
private def sites (q : ℕ) : (ZMod q × ZMod q × ZMod q × ZMod q) ≃ Site q Unit where
  toFun p := (vector q p.2.2.1, p.1, -p.2.1, vector q p.2.2.2)
  invFun t := (t.2.1, -t.2.2.1, t.1 (), t.2.2.2 ())
  left_inv := by rintro ⟨s,d,y,x⟩; simp [vector]
  right_inv := by rintro ⟨y,s,d,x⟩; simp [vector]

private theorem seed_read (ζ : ℂ) (i j : ZMod q × ZMod q) :
    seed q ζ i j = H (family q) ζ (axis q j) (axis q i) := by
  change ζ ^ (i.1 * j.1 + i.2 * fibre i.1 j.2).val =
    ζ ^ (j.1 * i.1 + ∑ _ : Unit, fibre i.1 j.2 * i.2).val
  rw [Fintype.sum_unique, mul_comm i.1, mul_comm i.2]

private def shift (u : (ZMod q)ˣ) : Equiv.Perm (ZMod q × ZMod q × ZMod q × ZMod q) :=
  (sites q).symm.permCongr (unitLetter (family q) u)

private theorem shift_read (u : (ZMod q)ˣ)
    (p : ZMod q × ZMod q × ZMod q × ZMod q) :
    shift u p = step u p := by
  rcases p with ⟨s,d,y,x⟩
  rw [shift, Equiv.permCongr_apply]
  let j := (fibre s).symm (fibre s y + (↑(u⁻¹) : ZMod q) * x)
  change (s + (↑(u⁻¹) : ZMod q) * (-d), -(-d), j, (u : ZMod q) *
    (fibre (s + (↑(u⁻¹) : ZMod q) * (-d)) j - fibre (s + (↑(u⁻¹) : ZMod q) * (-d)) y)) = _
  rw [mul_neg, ← sub_eq_add_neg, neg_neg]
  rfl

variable [NeZero q]

theorem seed_exact (hz : IsPrimitiveRoot ζ q) :
    (∀ i j, seed q ζ i j ^ q = 1) ∧ BHT11Amplify.hadamard (seed q ζ) ∧
    IsLeast (BHT11Levels.attainable (seed q ζ)) q := by
  obtain ⟨bal, roots, _⟩ := BHMain.Plant.Test.original hz (family q)
  have root (i j : ZMod q × ZMod q) : seed q ζ i j ^ q = 1 := by
    rw [seed_read]
    exact roots _ _
  have flat (i j : ZMod q × ZMod q) : seed q ζ i j * star (seed q ζ i j) = 1 := by
    rw [seed_read]
    exact bal.flat _ _
  have gram : Butson.SheetMeasure.Physical.Gram (fun i j => seed q ζ i j) := by
    intro i k
    simp only [seed_read]
    rw [Equiv.sum_comp (axis q) (fun j =>
      H (family q) ζ j (axis q i) * (starRingEnd ℂ) (H (family q) ζ j (axis q k)))]
    have h := bal.cols (axis q i) (axis q k)
    simp only [← Fintype.card_congr (axis q), (axis q).injective.eq_iff] at h
    exact h
  refine ⟨root, ⟨flat, fun i => (gram i i).trans (ite_eq_left rfl),
    fun i k ne => (gram i k).trans (ite_eq_right ne)⟩, ?_⟩
  apply BHMain.Box.least (Nat.pos_of_ne_zero (NeZero.ne q)) hz root
  obtain ⟨a,b,c,d,eq⟩ := BHMain.Plant.Test.corner hz (family q)
  refine ⟨(axis q).symm c, (axis q).symm d, (axis q).symm a, (axis q).symm b, ?_⟩
  simp only [seed_read, Equiv.apply_symm_apply]
  rw [eq, mul_comm (H (family q) ζ a d)]

private theorem column_read (ζ : ℂ) (p : ZMod q × ZMod q × ZMod q × ZMod q) :
    column ζ p = beam ζ (sites q p) ∘ cells q := by
  rcases p with ⟨s,d,y,x⟩
  funext i
  rcases i with ⟨⟨r,a⟩,t,j⟩
  change (if r = s ∧ j = y then ((q : ℂ)^2)⁻¹ * ζ ^ (a*x - d*t).val else 0) =
    beam ζ (sites q (s,d,y,x))
      (BHMain.Plant.Fourier.place (vector q j, r) (t, vector q a))
  rw [BHMain.Plant.Fourier.beam_place]
  have card : Fintype.card (BHMain.Plant.Fourier.Axis q Unit) = q^2 := by
    rw [← Fintype.card_congr (axis q), Fintype.card_prod, ZMod.card, sq]
  change _ = if (vector q j, r) = (vector q y, s) then
    (Fintype.card (BHMain.Plant.Fourier.Axis q Unit) : ℂ)⁻¹ *
      ζ ^ ((-d) * t + ∑ _ : Unit, x * a).val else 0
  rw [Fintype.sum_unique, card, Nat.cast_pow, mul_comm x, neg_mul, add_comm, ← sub_eq_add_neg]
  simp only [Prod.mk.injEq, (vector q).injective.eq_iff, and_comm]

private theorem direction_read (ζ : ℂ) (u : (ZMod q)ˣ) :
    direction (seed q ζ) u =
      (Literal.Bridge.letters q (H (family q) ζ) u).submatrix (cells q) (cells q) := by
  ext i j : 1
  unfold direction Literal.Bridge.letters Butson.SheetMeasure.rectangle
    Butson.SheetMeasure.Cyclo.twist
  simp only [Matrix.of_apply, Matrix.submatrix_apply, seed_read, Fintype.card_congr (axis q)]
  have c (a : (ZMod q × ZMod q) × (ZMod q × ZMod q)) : cells q a = (axis q a.2, axis q a.1) := rfl
  simp only [c]
  ring

private theorem column_back (ζ : ℂ) (p : Site q Unit) :
    beam ζ p ∘ cells q = column ζ ((sites q).symm p) := by
  rw [column_read, Equiv.apply_symm_apply]

private def columns (hz : IsPrimitiveRoot ζ q) :
    BHP2Finite.Frame (Ambient (ZMod q × ZMod q)) (ZMod q × ZMod q × ZMod q × ZMod q)
      ((ZMod q × ZMod q) × (ZMod q × ZMod q) → ℂ) where
  act g x := g.val.mulVec x
  mul := by
    intro g h x
    rw [Matrix.mulVec_mulVec]
    rfl
  unit := Matrix.one_mulVec
  beam := column ζ
  injective := by
    intro p r e
    rw [column_read, column_read] at e
    exact (sites q).injective (BHMain.Plant.Fourier.beam_injective hz
      ((cells q).surjective.injective_comp_right e))
  detect := by
    intro g h test
    have eq : g.val.submatrix (cells q).symm (cells q).symm =
        h.val.submatrix (cells q).symm (cells q).symm := by
      apply BHMain.Plant.Fourier.beam_ext hz
      intro p
      rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv,
        Equiv.symm_symm, column_back, test]
    apply Subtype.ext
    ext i j : 1
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      congrArg (fun M : Matrix (Cell q Unit) (Cell q Unit) ℂ => M (cells q i) (cells q j)) eq

private theorem on_column (hz : IsPrimitiveRoot ζ q) (u : (ZMod q)ˣ)
    (p : ZMod q × ZMod q × ZMod q × ZMod q) :
    (direction (seed q ζ) u).mulVec (column ζ p) = column ζ ((shift u)⁻¹ p) := by
  rw [direction_read, column_read, Matrix.submatrix_mulVec_equiv, column_read]
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    BHMain.Plant.Fourier.beam_image hz]
  have rel : sites q ((shift u)⁻¹ p) =
      (unitLetter (family q) u).symm (sites q p) := by
    change sites q ((sites q).symm ((unitLetter (family q) u).symm (sites q p))) = _
    rw [Equiv.apply_symm_apply]
  rw [rel]

/-- All unit twists of the actual row-keyed seed act in the same Fourier basis. -/
theorem model (hz : IsPrimitiveRoot ζ q) :
    permutationModel ζ (joint q (seed q ζ)) := by
  obtain ⟨ht, had, _⟩ := seed_exact hz
  have hb := BHMain.Box.balanced had
  rw [same_joint _ hz ht hb]
  let F := columns hz
  let A := Literal.letter (seed q ζ) hz ht hb
  let K := Subgroup.closure (Set.range (shift (q := q)))
  have read (u : (ZMod q)ˣ) : F.tracks (A u) (shift u)⁻¹ := by
    intro p
    change (A u).val.mulVec (column ζ p) = _
    rw [show (A u).val = direction (seed q ζ) u from (at_unit _ hz ht hb u).symm]
    exact on_column hz u p
  obtain ⟨e, track⟩ := F.transfer A shift read
  refine ⟨K.subtype.comp e.toMonoidHom, K.subtype_injective.comp e.injective, ?_, ?_⟩
  · intro g p
    exact track g p
  · intro u
    let g := Literal.liftLetter (seed q ζ) hz ht hb u
    have vg : g.val = A u := Literal.liftLetter_for_readback _ hz ht hb u
    have img : (e g).val = (shift u)⁻¹ := F.uniq_perm (track g) (vg.symm ▸ read u)
    refine ⟨g, ?_, ?_⟩
    · rw [vg]
      exact (at_unit _ hz ht hb u).symm
    intro p
    change (e g).val (step u p) = _
    rw [img, ← shift_read]
    exact (shift u).symm_apply_apply p


/-- A basis of physical velocity arrays, with coordinate pullback by each step. -/
theorem frame_exists (hz : IsPrimitiveRoot ζ q) :
    ∃ e : (ZMod q × ZMod q × ZMod q × ZMod q → ℂ) ≃ₗ[ℂ]
        ((ZMod q × ZMod q) × (ZMod q × ZMod q) → ℂ),
      ∀ (u : (ZMod q)ˣ) f,
        (direction (seed q ζ) u).mulVec (e f) = e (f ∘ step u) := by
  let M : Matrix ((ZMod q × ZMod q) × (ZMod q × ZMod q))
      (ZMod q × ZMod q × ZMod q × ZMod q) ℂ := Matrix.of fun i s => column ζ s i
  have recover (f : ZMod q × ZMod q × ZMod q × ZMod q → ℂ) (s) :
      BHMain.Plant.Fourier.read ζ (sites q s) ((M.mulVec f) ∘ (cells q).symm) = f s := by
    have expand : (M.mulVec f) ∘ (cells q).symm =
        fun t => ∑ j, beam ζ (sites q j) t * f j := by
      funext t
      change (∑ j, column ζ j ((cells q).symm t) * f j) = _
      simp only [column_read, Function.comp_apply, Equiv.apply_symm_apply]
    rw [expand]
    let L (j) := BHMain.Plant.Fourier.read ζ (sites q s) (beam ζ (sites q j))
    calc
      _ = ∑ j, L j * f j := by
        simp only [L, BHMain.Plant.Fourier.read, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = _ := by simp [L, BHMain.Plant.Fourier.read_beam hz]
  have inj : Function.Injective M.mulVecLin := by
    intro f g h
    funext s
    exact (recover f s).symm.trans ((congrArg
      (fun x => BHMain.Plant.Fourier.read ζ (sites q s) (x ∘ (cells q).symm)) h).trans
        (recover g s))
  let e := LinearEquiv.ofInjectiveOfFinrankEq M.mulVecLin inj (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, mul_assoc])
  have em (f) : e f = M.mulVec f := by
    change e.toLinearMap f = _
    rw [LinearEquiv.coe_ofInjectiveOfFinrankEq, Matrix.mulVecLin_apply]
  refine ⟨e, ?_⟩
  intro u f
  rw [em, em, Matrix.mulVec_mulVec]
  funext i
  change (∑ j, (direction (seed q ζ) u * M) i j * f j) = _
  refine Eq.trans ?_ (Equiv.sum_comp (shift u).symm (fun j => M i j * f (step u j)))
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← shift_read, Equiv.apply_symm_apply]
  exact congrArg (· * f j) (congrFun (on_column hz u j) i)

end BHT11SwapDensity
end
