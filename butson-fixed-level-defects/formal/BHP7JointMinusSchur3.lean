module

public import BHP7JointMinusInput

public section

noncomputable section
namespace Butson.EightGap.Spin.JointMinus
open JointRows

private theorem schur300 : slot 3 0 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 0 0) (by unfold chunks2; decide +kernel)

private theorem schur301 : slot 3 0 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 0 1) (by unfold chunks2; decide +kernel)

private theorem schur302 : slot 3 0 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 0 2) (by unfold chunks2; decide +kernel)

private theorem schur303 : slot 3 0 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 0 3) (by unfold chunks2; decide +kernel)

private theorem schur310 : slot 3 1 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 1 0) (by unfold chunks2; decide +kernel)

private theorem schur311 : slot 3 1 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 1 1) (by unfold chunks2; decide +kernel)

private theorem schur312 : slot 3 1 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 1 2) (by unfold chunks2; decide +kernel)

private theorem schur313 : slot 3 1 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 1 3) (by unfold chunks2; decide +kernel)

private theorem schur320 : slot 3 2 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 2 0) (by unfold chunks2; decide +kernel)

private theorem schur321 : slot 3 2 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 2 1) (by unfold chunks2; decide +kernel)

private theorem schur322 : slot 3 2 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 2 2) (by unfold chunks2; decide +kernel)

private theorem schur323 : slot 3 2 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 2 3) (by unfold chunks2; decide +kernel)

private theorem schur330 : slot 3 3 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 3 0) (by unfold chunks2; decide +kernel)

private theorem schur331 : slot 3 3 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 3 1) (by unfold chunks2; decide +kernel)

private theorem schur332 : slot 3 3 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 3 2) (by unfold chunks2; decide +kernel)

private theorem schur333 : slot 3 3 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 3 3) (by unfold chunks2; decide +kernel)

private theorem schur340 : slot 3 4 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 4 0) (by unfold chunks2; decide +kernel)

private theorem schur341 : slot 3 4 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 4 1) (by unfold chunks2; decide +kernel)

private theorem schur342 : slot 3 4 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 4 2) (by unfold chunks2; decide +kernel)

private theorem schur343 : slot 3 4 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 4 3) (by unfold chunks2; decide +kernel)

private theorem schur350 : slot 3 5 0 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 5 0) (by unfold chunks2; decide +kernel)

private theorem schur351 : slot 3 5 1 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 5 1) (by unfold chunks2; decide +kernel)

private theorem schur352 : slot 3 5 2 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 5 2) (by unfold chunks2; decide +kernel)

private theorem schur353 : slot 3 5 3 :=
  finish2 data.schurL data.schurR (JointRows.tagged 3 5 3) (by unfold chunks2; decide +kernel)

theorem stripe3 : ∀ j : Fin 6, ∀ k : Fin 4, slot 3 j k :=
  cover6 (fun j => ∀ k : Fin 4, slot 3 j k)
    (cover4 (slot 3 0) schur300 schur301 schur302 schur303)
    (cover4 (slot 3 1) schur310 schur311 schur312 schur313)
    (cover4 (slot 3 2) schur320 schur321 schur322 schur323)
    (cover4 (slot 3 3) schur330 schur331 schur332 schur333)
    (cover4 (slot 3 4) schur340 schur341 schur342 schur343)
    (cover4 (slot 3 5) schur350 schur351 schur352 schur353)

end Butson.EightGap.Spin.JointMinus
end
