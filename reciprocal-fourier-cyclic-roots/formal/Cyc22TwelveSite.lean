module

public import Cyc22TwelveEntry
public import Cyc22SquareKeys
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets

/-- Affine transformation of a single key. -/
abbrev changeKey (h a x : K) := h + a*x

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → push

noncomputable section
open scoped BigOperators

/-- Pair of parity and residue coordinates for a site. -/
@[expose] def coord (i : Fin 22) := (parity i, residue i)
/-- Site modulo twenty-two reconstructed from its parity and residue. -/
@[expose] def site (e : Fin 2) (x : K) : Fin 22 := c22ActualSiteAtCRT e x

theorem site_of_coord (i : Fin 22) : site (parity i) (residue i) = i :=
  site_key i

theorem coord_bijective : Function.Bijective coord := by
  apply (Fintype.bijective_iff_injective_and_card coord).mpr
  constructor
  · intro i j h
    have hs := congrArg (fun p : Fin 2 × K => site p.1 p.2) h
    exact (site_of_coord i).symm.trans (hs.trans (site_of_coord j))
  · simp [K, ZMod.card]

theorem coord_site (e : Fin 2) (x : K) :
    coord (site e x) = (e,x) := by
  obtain ⟨i,hi⟩ := coord_bijective.2 (e,x)
  have ha := congrArg Prod.fst hi
  have hb := congrArg Prod.snd hi
  change parity i = e at ha
  change residue i = x at hb
  have hs : site e x = i := by rw [← ha, ← hb, site_of_coord]
  exact (congrArg coord hs).trans hi

theorem parity_site (e : Fin 2) (x : K) : parity (site e x) = e :=
  congrArg Prod.fst (coord_site e x)

theorem residue_site (e : Fin 2) (x : K) : residue (site e x) = x :=
  congrArg Prod.snd (coord_site e x)

theorem key_read {U : Shore} (j : ↥U) : residue j.val ∈ keys U (parity j.val) := by
  apply mem_keys.mpr
  change site (parity j.val) (residue j.val) ∈ U
  rw [site_of_coord]
  exact j.property

/-- The other parity in the two-element index set. -/
@[expose] def opp (e : Fin 2) : Fin 2 := ⟨1 - e.val, by omega⟩
/-- Sign encoded by a parity bit. -/
@[expose] def bit (e : Fin 2) : ℂ := (-1 : ℂ)^e.val

theorem opp_ne (e : Fin 2) : opp e ≠ e := by
  intro h
  have h₁ := congrArg Fin.val h
  change 1 - e.val = e.val at h₁
  omega

theorem bit_zero : bit 0 = 1 := by simp [bit]
theorem bit_one : bit 1 = -1 := by simp [bit]

theorem sign_opp (e b : Fin 2) : sign (opp e) b = sign e b * bit b := by
  have he : e.val = 0 ∨ e.val = 1 := by omega
  change (-1 : ℂ)^((1 - e.val) * b.val) =
    (-1 : ℂ)^(e.val * b.val) * (-1 : ℂ)^b.val
  rcases he with h | h
  · simp [h]
  · rw [h, Nat.sub_self, zero_mul, pow_zero, one_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num

attribute [scoped instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Inverse affine formula subtracting the translation before division. -/
@[expose] def pull (t w y : K) : K := (y-t)/w

theorem push_pull {w : K} (hw : w ≠ 0) (t y : K) : push t w (pull t w y) = y := by
  unfold push pull
  field_simp
  ring

theorem pull_push {w : K} (hw : w ≠ 0) (t x : K) : pull t w (push t w x) = x := by
  unfold push pull
  field_simp
  ring

theorem push_inj {w : K} (hw : w ≠ 0) (t : K) : Function.Injective (push t w) :=
  fun x y h => (pull_push hw t x).symm.trans ((congrArg (pull t w) h).trans (pull_push hw t y))

theorem pull_inj {w : K} (hw : w ≠ 0) (t : K) : Function.Injective (pull t w) :=
  fun x y h => (push_pull hw t x).symm.trans ((congrArg (push t w) h).trans (push_pull hw t y))

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
