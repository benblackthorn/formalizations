module

public import Cyc22DigitsLabelCentralFlatJetDuoPolarity

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_recover

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- At least one row triple has nonzero centered cubic moment. -/
abbrev FreeRows (X : DuoPlate) := cub X.y ≠ 0 ∨ cub X.t ≠ 0

theorem tagged_free (w : Tag) : (tagged w).FreeRows := by
  obtain ⟨l,b⟩ := w
  fin_cases l <;> cases b <;> decide

variable {w z : Tag} {s a r d S A R D : F}

theorem recover_row (hy : Clean y) (hc : cub y ≠ 0)
    (ha : a ≠ 0) (hA : A ≠ 0)
    (hs : Sites (changeThree s a y) = Sites (changeThree S A y)) :
    s = S ∧ a = A := by
  obtain ⟨hm,_,hb⟩ := frame_stats (move_clean s ha hy) (move_clean S hA hy) hs
  rw [change_cube,change_cube] at hb
  have he : a = A := by
    calc
      _ = (a^3)^7 := (cube_recover _).symm
      _ = (A^3)^7 := congrArg (fun x : F => x^7) (mul_right_cancel₀ hc hb)
      _ = _ := cube_recover _
  rw [change_mean,change_mean,he] at hm
  exact ⟨add_right_cancel hm,he⟩

theorem row_parameters (hx : X.Cleanly) (hf : X.FreeRows)
    (ha : a ≠ 0) (hA : A ≠ 0)
    (hs : Same (X.travel s a r d) (X.travel S A R D)) : s = S ∧ a = A := by
  rcases hf with h|h
  · exact recover_row hx.1 h ha hA hs.1
  exact recover_row hx.2.1 h ha hA hs.2.1

theorem tagged_columns (ha : a ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0)
    (hs : Same ((tagged w).travel s a r d) ((tagged z).travel S A R D)) :
    w = z ∧ r = R ∧ d = D := by
  obtain ⟨ht,hg⟩ := hs.sums ((tagged_clean w).travel s ha r hd)
    ((tagged_clean z).travel S hA R hD)
  rw [sums_top,sums_top] at ht
  rw [sums_gap,sums_gap] at hg
  have he : changeKeys r d (tagged w).N = changeKeys R D (tagged z).N :=
    hs.2.2.2.2
  rw [tagged_negative,tagged_negative] at he
  exact tags_recovered hd hD he ht hg

/-- Recover every bit and field parameter from equality
of the actual ordered masks. The row triple of type P
may be reflection-invariant; the other triple is not. -/
theorem unpack (ha : a ≠ 0) (hd : d ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0)
    (he : ((tagged w).travel s a r d).face b c =
          ((tagged z).travel S A R D).face i j) :
    w = z ∧ b = i ∧ c = j ∧ s = S ∧ a = A ∧ r = R ∧ d = D := by
  obtain ⟨hb,hc,hs⟩ := unface ((tagged_clean w).travel s ha r hd)
    ((tagged_clean z).travel S hA R hD) he
  obtain ⟨hw,hr,hd'⟩ := tagged_columns ha hd hA hD hs
  subst z
  obtain ⟨hu,hv⟩ := row_parameters (tagged_clean w) (tagged_free w) ha hA hs
  exact ⟨rfl,hb,hc,hu,hv,hr,hd'⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
