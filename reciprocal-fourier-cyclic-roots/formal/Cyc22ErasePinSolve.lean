module

public import Cyc22ErasePinKernel

public section

/- Reindex rows only to make the matrix an endomorphism. All
   returned equations and the unique solution are at the old labels. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {h w : G → ℂ}

/-- Reindexed linear map of the pinned transform equations. -/
@[expose] def border (q : ℂ) (I : ↥A) (L : ↥V) (e : ↥V ≃ ↥A) :
    (↥V → ℂ) →ₗ[ℂ] (↥V → ℂ) where
  toFun p j := rowPlus q V I.val L p (e j).val
  map_add' p u := by
    have add : pad V (p + u) = pad V p + pad V u := by
      funext i
      by_cases hi : i ∈ V <;> simp [pad,Flags.fill,Boundary.pad,hi]
    funext j
    change rowPlus q V I.val L (p + u) (e j).val =
      rowPlus q V I.val L p (e j).val + rowPlus q V I.val L u (e j).val
    have lin : fwd q (pad V (p + u)) (e j).val =
        fwd q (pad V p) (e j).val + fwd q (pad V u) (e j).val := by
      rw [add]
      exact map_add (readWave q (e j).val) _ _
    simp only [rowPlus,lin,Pi.add_apply]
    ring
  map_smul' c p := by
    have scale : pad V (c • p) = c • pad V p := by
      funext i
      by_cases hi : i ∈ V <;> simp [pad,Flags.fill,Boundary.pad,hi]
    funext j
    change rowPlus q V I.val L (c • p) (e j).val =
      c * rowPlus q V I.val L p (e j).val
    have lin : fwd q (pad V (c • p)) (e j).val = c * fwd q (pad V p) (e j).val := by
      rw [scale]
      exact map_smul (readWave q (e j).val) c _
    simp only [rowPlus,lin,Pi.smul_apply,smul_eq_mul]
    ring

theorem invertible (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (line : Lines q A V h w) (I : ↥A) (L : ↥V) (e : ↥V ≃ ↥A) :
    Function.Bijective (border q I L e) := by
  have inj : Function.Injective (border q I L e) := by
    intro p u eqn
    have zero : border q I L e (p-u) = 0 := by rw [map_sub,eqn,sub_self]
    apply sub_eq_zero.mp
    apply border_zero cv rk line I L
    intro i hi
    let t : ↥A := ⟨i,hi⟩
    have atRow := congrFun zero (e.symm t)
    change rowPlus q V I.val L (p-u) (e (e.symm t)).val = 0 at atRow
    rw [e.apply_symm_apply] at atRow
    exact atRow
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem prescribe_rows (ca : A.card = 11) (cv : V.card = 11)
    (rk : (subFourier q A V).rank = 10) (line : Lines q A V h w)
    (I : ↥A) (L : ↥V) (b : G → ℂ) :
    ∃! p : ↥V → ℂ, ∀ i ∈ A, rowPlus q V I.val L p i = b i := by
  let e : ↥V ≃ ↥A := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,cv,ca])
  obtain ⟨inj,onto⟩ := invertible cv rk line I L e
  obtain ⟨p,hp⟩ := onto (fun j => b (e j).val)
  refine ⟨p,?_,?_⟩
  · intro i hi
    let t : ↥A := ⟨i,hi⟩
    have atRow := congrFun hp (e.symm t)
    change rowPlus q V I.val L p (e (e.symm t)).val = b (e (e.symm t)).val at atRow
    rw [e.apply_symm_apply] at atRow
    exact atRow
  · intro u hu
    apply inj
    rw [hp]
    funext j
    exact hu (e j).val (e j).property

/-- Zero value at the pinned column with reciprocal conditions on the selected rows. -/
@[expose] def Pinned (q : ℂ) (A V : Finset G) (h : G → ℂ) (L : ↥V) (p : ↥V → ℂ) : Prop :=
  p L = 0 ∧ ∀ i ∈ A, h i * wave q (RadialBlock.fill q V h p) i = 1

theorem pin_iff (ca : A.card = 11) (cv : V.card = 11) (line : Lines q A V h w)
    (I : ↥A) (L : ↥V) (p : ↥V → ℂ) :
    Pinned q A V h L p ↔
      ∀ i ∈ A, rowPlus q V I.val L p i = alpha q V h i := by
  rw [Pinned,heavy line]
  constructor
  · rintro ⟨pin,ok⟩ i hi
    rw [rowPlus,pin,mul_zero,add_zero,ok i hi]
  · intro ok
    have eval := pairing line I L p
    have sum : (∑ i ∈ A, h i * rowPlus q V I.val L p i) =
        ∑ i ∈ A, h i * alpha q V h i :=
      Finset.sum_congr rfl (fun i hi => congrArg (h i * ·) (ok i hi))
    have gc : Fintype.card G = 22 := ZMod.card 22
    have ct : (Vᶜ).card = 11 := by rw [Finset.card_compl,gc,cv]
    rw [sum,charge line,ca,ct,sub_self] at eval
    have pin := (mul_eq_zero.mp eval.symm).resolve_left ((line.1 I.val).mpr I.property)
    refine ⟨pin,?_⟩
    intro i hi
    simpa only [rowPlus,pin,mul_zero,add_zero] using ok i hi

theorem solve (ca : A.card = 11) (cv : V.card = 11)
    (rk : (subFourier q A V).rank = 10) (line : Lines q A V h w)
    (I : ↥A) (L : ↥V) : ∃! p : ↥V → ℂ, Pinned q A V h L p := by
  obtain ⟨p,hp,unique⟩ := prescribe_rows ca cv rk line I L (alpha q V h)
  exact ⟨p,(pin_iff ca cv line I L p).mpr hp,
    fun t ht => unique t ((pin_iff ca cv line I L t).mp ht)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
end
