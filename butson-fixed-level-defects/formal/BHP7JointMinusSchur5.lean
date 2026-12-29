module

public import BHP7JointMinusInput

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

private theorem schur500 : slot 5 0 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 0 0) (by unfold chunks2; decide +kernel)

private theorem schur501 : slot 5 0 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 0 1) (by unfold chunks2; decide +kernel)

private theorem schur502 : slot 5 0 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 0 2) (by unfold chunks2; decide +kernel)

private theorem schur503 : slot 5 0 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 0 3) (by unfold chunks2; decide +kernel)

private theorem schur510 : slot 5 1 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 1 0) (by unfold chunks2; decide +kernel)

private theorem schur511 : slot 5 1 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 1 1) (by unfold chunks2; decide +kernel)

private theorem schur512 : slot 5 1 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 1 2) (by unfold chunks2; decide +kernel)

private theorem schur513 : slot 5 1 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 1 3) (by unfold chunks2; decide +kernel)

private theorem schur520 : slot 5 2 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 2 0) (by unfold chunks2; decide +kernel)

private theorem schur521 : slot 5 2 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 2 1) (by unfold chunks2; decide +kernel)

private theorem schur522 : slot 5 2 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 2 2) (by unfold chunks2; decide +kernel)

private theorem schur523 : slot 5 2 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 2 3) (by unfold chunks2; decide +kernel)

private theorem schur530 : slot 5 3 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 3 0) (by unfold chunks2; decide +kernel)

private theorem schur531 : slot 5 3 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 3 1) (by unfold chunks2; decide +kernel)

private theorem schur532 : slot 5 3 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 3 2) (by unfold chunks2; decide +kernel)

private theorem schur533 : slot 5 3 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 3 3) (by unfold chunks2; decide +kernel)

private theorem schur540 : slot 5 4 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 4 0) (by unfold chunks2; decide +kernel)

private theorem schur541 : slot 5 4 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 4 1) (by unfold chunks2; decide +kernel)

private theorem schur542 : slot 5 4 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 4 2) (by unfold chunks2; decide +kernel)

private theorem schur543 : slot 5 4 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 4 3) (by unfold chunks2; decide +kernel)

private theorem schur550 : slot 5 5 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 5 0) (by unfold chunks2; decide +kernel)

private theorem schur551 : slot 5 5 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 5 1) (by unfold chunks2; decide +kernel)

private theorem schur552 : slot 5 5 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 5 2) (by unfold chunks2; decide +kernel)

private theorem schur553 : slot 5 5 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 5 5 3) (by unfold chunks2; decide +kernel)

theorem stripe5 : ∀ j : Fin 6, ∀ k : Fin 4, slot 5 j k :=
  cover6 (fun j => ∀ k : Fin 4, slot 5 j k)
    (cover4 (slot 5 0) schur500 schur501 schur502 schur503)
    (cover4 (slot 5 1) schur510 schur511 schur512 schur513)
    (cover4 (slot 5 2) schur520 schur521 schur522 schur523)
    (cover4 (slot 5 3) schur530 schur531 schur532 schur533)
    (cover4 (slot 5 4) schur540 schur541 schur542 schur543)
    (cover4 (slot 5 5) schur550 schur551 schur552 schur553)

end Butson.EightGap.Spin.JointMinus
end
