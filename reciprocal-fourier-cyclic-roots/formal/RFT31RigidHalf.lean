module

public import RFT31RigidColors

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem halvesA (d : Phase) :
    bins (difference (rigid false) 13) (fun _ => 1) d = uniform d := by
  refine all_colors (P := fun a =>
    bins (difference (rigid false) 13) (fun _ => 1) a = uniform a) ?_ d
  intro i
  fin_cases i <;> rfl

theorem halvesB (d : Phase) :
    bins (difference (rigid true) 13) (fun _ => 1) d = uniform d := by
  refine all_colors (P := fun a =>
    bins (difference (rigid true) 13) (fun _ => 1) a = uniform a) ?_ d
  intro i
  fin_cases i <;> rfl

theorem halves (b : Bool) (d : Phase) :
    bins (difference (rigid b) 13) (fun _ => 1) d = uniform d := by
  cases b
  · exact halvesA d
  · exact halvesB d

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
