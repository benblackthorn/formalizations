module

public import BHP7JointMinusInput

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

private theorem schur200 : slot 2 0 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 0 0) (by unfold chunks2; decide +kernel)

private theorem schur201 : slot 2 0 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 0 1) (by unfold chunks2; decide +kernel)

private theorem schur202 : slot 2 0 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 0 2) (by unfold chunks2; decide +kernel)

private theorem schur203 : slot 2 0 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 0 3) (by unfold chunks2; decide +kernel)

private theorem schur210 : slot 2 1 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 1 0) (by unfold chunks2; decide +kernel)

private theorem schur211 : slot 2 1 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 1 1) (by unfold chunks2; decide +kernel)

private theorem schur212 : slot 2 1 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 1 2) (by unfold chunks2; decide +kernel)

private theorem schur213 : slot 2 1 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 1 3) (by unfold chunks2; decide +kernel)

private theorem schur220 : slot 2 2 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 2 0) (by unfold chunks2; decide +kernel)

private theorem schur221 : slot 2 2 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 2 1) (by unfold chunks2; decide +kernel)

private theorem schur222 : slot 2 2 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 2 2) (by unfold chunks2; decide +kernel)

private theorem schur223 : slot 2 2 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 2 3) (by unfold chunks2; decide +kernel)

private theorem schur230 : slot 2 3 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 3 0) (by unfold chunks2; decide +kernel)

private theorem schur231 : slot 2 3 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 3 1) (by unfold chunks2; decide +kernel)

private theorem schur232 : slot 2 3 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 3 2) (by unfold chunks2; decide +kernel)

private theorem schur233 : slot 2 3 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 3 3) (by unfold chunks2; decide +kernel)

private theorem schur240 : slot 2 4 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 4 0) (by unfold chunks2; decide +kernel)

private theorem schur241 : slot 2 4 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 4 1) (by unfold chunks2; decide +kernel)

private theorem schur242 : slot 2 4 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 4 2) (by unfold chunks2; decide +kernel)

private theorem schur243 : slot 2 4 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 4 3) (by unfold chunks2; decide +kernel)

private theorem schur250 : slot 2 5 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 5 0) (by unfold chunks2; decide +kernel)

private theorem schur251 : slot 2 5 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 5 1) (by unfold chunks2; decide +kernel)

private theorem schur252 : slot 2 5 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 5 2) (by unfold chunks2; decide +kernel)

private theorem schur253 : slot 2 5 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 2 5 3) (by unfold chunks2; decide +kernel)

theorem stripe2 : ∀ j : Fin 6, ∀ k : Fin 4, slot 2 j k :=
  cover6 (fun j => ∀ k : Fin 4, slot 2 j k)
    (cover4 (slot 2 0) schur200 schur201 schur202 schur203)
    (cover4 (slot 2 1) schur210 schur211 schur212 schur213)
    (cover4 (slot 2 2) schur220 schur221 schur222 schur223)
    (cover4 (slot 2 3) schur230 schur231 schur232 schur233)
    (cover4 (slot 2 4) schur240 schur241 schur242 schur243)
    (cover4 (slot 2 5) schur250 schur251 schur252 schur253)

end Butson.EightGap.Spin.JointMinus
end
