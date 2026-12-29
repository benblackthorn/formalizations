module

public import RFT31A31Switch

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

theorem located31 {u y v : ℂ} (hu : IsPrimitiveRoot u 3)
    (hy : y^13 = 1) (nv : v ≠ 0) (k : Slot) (ε j : Bool)
    (loc : v = scalar31 (sign ε)*y^k.val ∨
      v = scalar31 (sign ε)*y^k.val*wing31 u j) :
    Forces31 u y v := by
  refine ⟨k,ε,j,?_⟩
  intro A m c hA
  dsimp only
  intro h
  let η := y^(anchor31 k).val
  let Y := y^k.val
  let M := value η m
  let C := value η c
  let X := Y*(scalar31 (sign ε)*C)
  let Z := Y^12*(scalar31 (sign ε)*star C)
  have he : η^13=1 := power13 hy (anchor31 k).val
  have hY : Y^13=1 := power13 hy k.val
  have fm : Still31 y M := fun _ _ t => (t.pow (anchor31 k).val).bank m
  have fx : Still31 y X := by
    intro z w t
    have s := Path31.rat (z:=z) (w:=w) (sign ε)
    exact (t.pow k.val).mul (s.mul ((t.pow (anchor31 k).val).bank c))
  have fz : Still31 y Z := by
    intro z w t
    have s := Path31.rat (z:=z) (w:=w) (sign ε)
    exact ((t.pow k.val).pow 12).mul
      (s.mul ((t.pow (anchor31 k).val).star_bank he c))
  rcases loc with hplain | hmixed
  · have g := enter31 ε hY (one_mul (1 : ℂ)) nv
      (hplain.trans (mul_one _).symm) h
    simp only [one_mul] at g
    exact (blank31 hu.pow_eq_one hy hA fm fx fz g).elim
  · have g := enter31 ε hY (opposite31 hu j).uv nv hmixed h
    exact paint31 j hu hy fm fx fz g

theorem conductor_done : Conductor31 := by
  intro u y v hu hy nv tv
  by_cases hv : v^78=1
  · obtain ⟨k,ε,j,loc⟩ := position31 hu hy hv
    exact located31 hu hy.pow_eq_one nv k ε j loc
  · refine ⟨0,false,false,?_⟩
    intro A m c hA
    dsimp only
    intro h
    have he := power13 hy.pow_eq_one (anchor31 0).val
    exact (hv (phase_order31 hu.pow_eq_one he nv tv hA m c h)).elim

/-- Torsion only, with the literal P31/A labels, both primitive roots,
every nonempty proper original mask, and every integer target. -/
theorem avoids_A31 : Avoids p31A := by
  intro q ω z hq hω hz S hs hl tgt hzero
  exact zero_refutes31 hq hω hz S hs hl tgt hzero conductor_done

end RFT31.OriginalSix.Pilot
