module

public import Cyc22ErasePinSolve

public section

/- Row-probe surjectivity proves proportionality of the left
   lines without a new rank computation on another matrix. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {h w h' w' : G → ℂ}

theorem left_scale (ca : A.card = 11) (cv : V.card = 11)
    (rk : (subFourier q A V).rank = 10) (line : Lines q A V h w)
    (other : Lines q A V h' w') (I : ↥A) (L : ↥V) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, h' i = c * h i := by
  let c := h' I.val / h I.val
  have at_I : c * h I.val = h' I.val := div_mul_cancel₀ _ ((line.1 I.val).mpr I.property)
  have nz : c ≠ 0 := by
    intro zero
    exact (other.1 I.val).mpr I.property (by rw [← at_I,zero,zero_mul])
  refine ⟨c,nz,?_⟩
  intro i
  by_cases hi : i ∈ A
  · obtain ⟨p,hp,_⟩ := prescribe_rows ca cv rk line I L (probe i)
    have sample (d b : G → ℂ) (db : Lines q A V d b) : d i = d I.val * p L := by
      have eqn : (∑ j ∈ A, d j * rowPlus q V I.val L p j) =
          ∑ j ∈ A, d j * probe i j :=
        Finset.sum_congr rfl (fun j hj => congrArg (d j * ·) (hp j hj))
      rw [pairing db I L p,read_probe A d i hi] at eqn
      exact eqn.symm
    rw [sample h' w' other,sample h w line,← mul_assoc,at_I]
  · have off : h i = 0 := by
      by_contra ne
      exact hi ((line.1 i).mp ne)
    have off' : h' i = 0 := by
      by_contra ne
      exact hi ((other.1 i).mp ne)
    rw [off,off',mul_zero]

theorem right_scale (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (line : Lines q A V h w) (other : Lines q A V h' w') (L : ↥V) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ j, w' j = d * w j := by
  obtain ⟨d,form⟩ := along cv rk line L (right_null other)
  refine ⟨d,?_,form⟩
  intro z
  exact (other.2.1 L.val).mpr L.property (by rw [form,z,zero_mul])

theorem wave_scale (q : ℂ) {v u : G → ℂ} {c : ℂ}
    (form : ∀ i, u i = c * v i) (j : G) :
    wave q u j = c * wave q v j := by
  have e : u = c • v := funext form
  rw [e,← wave_read,← wave_read]
  exact map_smul (readWave q j) c v

theorem wave_diff (q : ℂ) (z z' : G → ℂ) (c : ℂ) (i : G) :
    fwd q (c • z' - z) i = c * wave q z' i - wave q z i := by
  rw [← wave_read,← wave_read]
  change readWave q i (c • z' - z) = c * readWave q i z' - readWave q i z
  rw [map_sub,map_smul,smul_eq_mul]

theorem shift (cv : V.card = 11) (rk : (subFourier q A V).rank = 10)
    (line : Lines q A V h w) (other : Lines q A V h' w') (L : ↥V)
    {c : ℂ} (scale : ∀ i, h' i = c * h i)
    (p p' : ↥V → ℂ)
    (time : ∀ i ∈ A, h i * wave q (RadialBlock.fill q V h p) i = 1)
    (time' : ∀ i ∈ A, h' i * wave q (RadialBlock.fill q V h' p') i = 1) :
    ∃ t : ℂ, ∀ j, c * RadialBlock.fill q V h' p' j =
        RadialBlock.fill q V h p j + t * w j := by
  let z := RadialBlock.fill q V h p
  let z' := RadialBlock.fill q V h' p'
  have mem : c • z' - z ∈ K q A V := by
    constructor
    · intro j hj
      have hit : j ∈ Vᶜ := Finset.mem_compl.mpr hj
      change c * z' j - z j = 0
      apply sub_eq_zero.mpr
      apply mul_left_cancel₀ ((line.2.2.1 j).mpr hit)
      have a : wave q h' j * z' j = 1 := forced other.2.2.1 p' j hit
      have b : wave q h j * z j = 1 := forced line.2.2.1 p j hit
      rw [wave_scale q scale j] at a
      rw [mul_left_comm,← mul_assoc,a,b]
    · intro i hi
      rw [wave_diff]
      apply sub_eq_zero.mpr
      apply mul_left_cancel₀ ((line.1 i).mpr hi)
      have a : h' i * wave q z' i = 1 := time' i hi
      have b : h i * wave q z i = 1 := time i hi
      rw [scale i] at a
      rw [mul_left_comm,← mul_assoc,a,b]
  obtain ⟨t,form⟩ := along cv rk line L mem
  refine ⟨t,?_⟩
  intro j
  have e : c * z' j - z j = t * w j := form j
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock.Pin
end
