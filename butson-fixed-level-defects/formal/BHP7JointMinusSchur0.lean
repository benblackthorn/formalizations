module

public import BHP7JointMinusInput

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

private theorem schur000 : slot 0 0 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 0 0) (by unfold chunks2; decide +kernel)

private theorem schur001 : slot 0 0 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 0 1) (by unfold chunks2; decide +kernel)

private theorem schur002 : slot 0 0 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 0 2) (by unfold chunks2; decide +kernel)

private theorem schur003 : slot 0 0 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 0 3) (by unfold chunks2; decide +kernel)

private theorem schur010 : slot 0 1 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 1 0) (by unfold chunks2; decide +kernel)

private theorem schur011 : slot 0 1 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 1 1) (by unfold chunks2; decide +kernel)

private theorem schur012 : slot 0 1 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 1 2) (by unfold chunks2; decide +kernel)

private theorem schur013 : slot 0 1 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 1 3) (by unfold chunks2; decide +kernel)

private theorem schur020 : slot 0 2 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 2 0) (by unfold chunks2; decide +kernel)

private theorem schur021 : slot 0 2 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 2 1) (by unfold chunks2; decide +kernel)

private theorem schur022 : slot 0 2 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 2 2) (by unfold chunks2; decide +kernel)

private theorem schur023 : slot 0 2 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 2 3) (by unfold chunks2; decide +kernel)

private theorem schur030 : slot 0 3 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 3 0) (by unfold chunks2; decide +kernel)

private theorem schur031 : slot 0 3 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 3 1) (by unfold chunks2; decide +kernel)

private theorem schur032 : slot 0 3 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 3 2) (by unfold chunks2; decide +kernel)

private theorem schur033 : slot 0 3 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 3 3) (by unfold chunks2; decide +kernel)

private theorem schur040 : slot 0 4 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 4 0) (by unfold chunks2; decide +kernel)

private theorem schur041 : slot 0 4 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 4 1) (by unfold chunks2; decide +kernel)

private theorem schur042 : slot 0 4 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 4 2) (by unfold chunks2; decide +kernel)

private theorem schur043 : slot 0 4 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 4 3) (by unfold chunks2; decide +kernel)

private theorem schur050 : slot 0 5 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 5 0) (by unfold chunks2; decide +kernel)

private theorem schur051 : slot 0 5 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 5 1) (by unfold chunks2; decide +kernel)

private theorem schur052 : slot 0 5 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 5 2) (by unfold chunks2; decide +kernel)

private theorem schur053 : slot 0 5 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 0 5 3) (by unfold chunks2; decide +kernel)

theorem stripe0 : ∀ j : Fin 6, ∀ k : Fin 4, slot 0 j k :=
  cover6 (fun j => ∀ k : Fin 4, slot 0 j k)
    (cover4 (slot 0 0) schur000 schur001 schur002 schur003)
    (cover4 (slot 0 1) schur010 schur011 schur012 schur013)
    (cover4 (slot 0 2) schur020 schur021 schur022 schur023)
    (cover4 (slot 0 3) schur030 schur031 schur032 schur033)
    (cover4 (slot 0 4) schur040 schur041 schur042 schur043)
    (cover4 (slot 0 5) schur050 schur051 schur052 schur053)

end Butson.EightGap.Spin.JointMinus
end
