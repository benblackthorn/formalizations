module

public import BHP7JointMinusInput

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

private theorem schur100 : slot 1 0 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 0 0) (by unfold chunks2; decide +kernel)

private theorem schur101 : slot 1 0 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 0 1) (by unfold chunks2; decide +kernel)

private theorem schur102 : slot 1 0 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 0 2) (by unfold chunks2; decide +kernel)

private theorem schur103 : slot 1 0 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 0 3) (by unfold chunks2; decide +kernel)

private theorem schur110 : slot 1 1 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 1 0) (by unfold chunks2; decide +kernel)

private theorem schur111 : slot 1 1 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 1 1) (by unfold chunks2; decide +kernel)

private theorem schur112 : slot 1 1 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 1 2) (by unfold chunks2; decide +kernel)

private theorem schur113 : slot 1 1 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 1 3) (by unfold chunks2; decide +kernel)

private theorem schur120 : slot 1 2 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 2 0) (by unfold chunks2; decide +kernel)

private theorem schur121 : slot 1 2 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 2 1) (by unfold chunks2; decide +kernel)

private theorem schur122 : slot 1 2 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 2 2) (by unfold chunks2; decide +kernel)

private theorem schur123 : slot 1 2 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 2 3) (by unfold chunks2; decide +kernel)

private theorem schur130 : slot 1 3 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 3 0) (by unfold chunks2; decide +kernel)

private theorem schur131 : slot 1 3 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 3 1) (by unfold chunks2; decide +kernel)

private theorem schur132 : slot 1 3 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 3 2) (by unfold chunks2; decide +kernel)

private theorem schur133 : slot 1 3 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 3 3) (by unfold chunks2; decide +kernel)

private theorem schur140 : slot 1 4 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 4 0) (by unfold chunks2; decide +kernel)

private theorem schur141 : slot 1 4 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 4 1) (by unfold chunks2; decide +kernel)

private theorem schur142 : slot 1 4 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 4 2) (by unfold chunks2; decide +kernel)

private theorem schur143 : slot 1 4 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 4 3) (by unfold chunks2; decide +kernel)

private theorem schur150 : slot 1 5 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 5 0) (by unfold chunks2; decide +kernel)

private theorem schur151 : slot 1 5 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 5 1) (by unfold chunks2; decide +kernel)

private theorem schur152 : slot 1 5 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 5 2) (by unfold chunks2; decide +kernel)

private theorem schur153 : slot 1 5 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 1 5 3) (by unfold chunks2; decide +kernel)

theorem stripe1 : ∀ j : Fin 6, ∀ k : Fin 4, slot 1 j k :=
  cover6 (fun j => ∀ k : Fin 4, slot 1 j k)
    (cover4 (slot 1 0) schur100 schur101 schur102 schur103)
    (cover4 (slot 1 1) schur110 schur111 schur112 schur113)
    (cover4 (slot 1 2) schur120 schur121 schur122 schur123)
    (cover4 (slot 1 3) schur130 schur131 schur132 schur133)
    (cover4 (slot 1 4) schur140 schur141 schur142 schur143)
    (cover4 (slot 1 5) schur150 schur151 schur152 schur153)

end Butson.EightGap.Spin.JointMinus
end
