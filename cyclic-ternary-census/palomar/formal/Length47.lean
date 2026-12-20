module

public import InertRows01
public import InertRows02

public section

namespace TernaryMate

/-- The length-47 words and their inert-prime certificates, in catalogue order. -/
@[expose] def excludedShores : List InertWitness :=
  rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10
    ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18

theorem excludedShores_checked : excludedShores.all InertWitness.check = true := by
  simp only [excludedShores, List.all_append, rows01_checked, rows02_checked, rows03_checked,
    rows04_checked, rows05_checked, rows06_checked, rows07_checked, rows08_checked, rows09_checked,
    rows10_checked, rows11_checked, rows12_checked, rows13_checked, rows14_checked, rows15_checked,
    rows16_checked, rows17_checked, rows18_checked, Bool.and_self]

theorem excludedShores_length : excludedShores.length = 1125 := by decide +kernel

theorem excludedShores_distinct : (excludedShores.map (fun v => v.point.digits)).Nodup := by
  decide +kernel

theorem excludedShores_no_mate {v : InertWitness} (h : v ∈ excludedShores) :
    ¬ ∃ b, ∀ s : ZMod 47, s ≠ 0 →
      Census.lag (Census.digits v.point.digits) s + Census.lag b s = -2 :=
  v.sound (List.all_eq_true.mp excludedShores_checked _ h)

end TernaryMate
