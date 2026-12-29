module

public import BHP7JointMinusInput

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

private theorem schur400 : slot 4 0 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 0 0) (by unfold chunks2; decide +kernel)

private theorem schur401 : slot 4 0 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 0 1) (by unfold chunks2; decide +kernel)

private theorem schur402 : slot 4 0 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 0 2) (by unfold chunks2; decide +kernel)

private theorem schur403 : slot 4 0 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 0 3) (by unfold chunks2; decide +kernel)

private theorem schur410 : slot 4 1 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 1 0) (by unfold chunks2; decide +kernel)

private theorem schur411 : slot 4 1 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 1 1) (by unfold chunks2; decide +kernel)

private theorem schur412 : slot 4 1 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 1 2) (by unfold chunks2; decide +kernel)

private theorem schur413 : slot 4 1 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 1 3) (by unfold chunks2; decide +kernel)

private theorem schur420 : slot 4 2 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 2 0) (by unfold chunks2; decide +kernel)

private theorem schur421 : slot 4 2 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 2 1) (by unfold chunks2; decide +kernel)

private theorem schur422 : slot 4 2 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 2 2) (by unfold chunks2; decide +kernel)

private theorem schur423 : slot 4 2 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 2 3) (by unfold chunks2; decide +kernel)

private theorem schur430 : slot 4 3 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 3 0) (by unfold chunks2; decide +kernel)

private theorem schur431 : slot 4 3 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 3 1) (by unfold chunks2; decide +kernel)

private theorem schur432 : slot 4 3 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 3 2) (by unfold chunks2; decide +kernel)

private theorem schur433 : slot 4 3 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 3 3) (by unfold chunks2; decide +kernel)

private theorem schur440 : slot 4 4 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 4 0) (by unfold chunks2; decide +kernel)

private theorem schur441 : slot 4 4 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 4 1) (by unfold chunks2; decide +kernel)

private theorem schur442 : slot 4 4 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 4 2) (by unfold chunks2; decide +kernel)

private theorem schur443 : slot 4 4 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 4 3) (by unfold chunks2; decide +kernel)

private theorem schur450 : slot 4 5 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 5 0) (by unfold chunks2; decide +kernel)

private theorem schur451 : slot 4 5 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 5 1) (by unfold chunks2; decide +kernel)

private theorem schur452 : slot 4 5 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 5 2) (by unfold chunks2; decide +kernel)

private theorem schur453 : slot 4 5 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 4 5 3) (by unfold chunks2; decide +kernel)

theorem stripe4 : ∀ j : Fin 6, ∀ k : Fin 4, slot 4 j k :=
  cover6 (fun j => ∀ k : Fin 4, slot 4 j k)
    (cover4 (slot 4 0) schur400 schur401 schur402 schur403)
    (cover4 (slot 4 1) schur410 schur411 schur412 schur413)
    (cover4 (slot 4 2) schur420 schur421 schur422 schur423)
    (cover4 (slot 4 3) schur430 schur431 schur432 schur433)
    (cover4 (slot 4 4) schur440 schur441 schur442 schur443)
    (cover4 (slot 4 5) schur450 schur451 schur452 schur453)

end Butson.EightGap.Spin.JointMinus
end
