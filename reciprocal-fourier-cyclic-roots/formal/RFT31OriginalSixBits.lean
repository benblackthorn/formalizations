module

public import RFT31OriginalSixMinority

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

/-- Colour difference between two positions half a period apart. -/
abbrev antipodal18 (a : Fin 6) (b : Bool) (x : Time) : ℤ :=
  gapC (SixInputs.X a) b x (x+13)

/-- Twice either of the two antipodal equal-colour centres. -/
abbrev axis18 (a : Fin 6) (b : Bool) : Time :=
  if (a.val = 0 ∧ b = false) ∨ (a.val = 3 ∧ b = true) then 6
  else if a.val = 5 ∧ b = true then 12 else 0

/-- Both residues are independent of a simultaneous sign change. -/
abbrev bits18 (u v : ℤ) : ℕ :=
  (if (2 : ℤ) ∣ v then 0 else 2) + (if (6 : ℤ) ∣ u + 2*v then 1 else 0)

theorem radial_read18 (a : Fin 6) (b : Bool) :
    radial18 a → ∀ z : Time, (SixInputs.X a).height b z = 0 →
      ((6 : ℤ) ∣ antipodal18 a b z → z + z = axis18 a b) ∧
      (¬ (6 : ℤ) ∣ antipodal18 a b z →
        bits18 (antipodal18 a b z) (antipodal18 a b (axis18 a b - z)) = a.val - 2) := by
  fin_cases a <;> cases b <;> decide

/-- Reference position three for the first of six inputs and zero otherwise. -/
abbrev centreA18 (d : Fin 6) : Time := if d.val = 0 then 3 else 0

/-- Marked position for the selected one of the six inputs. -/
abbrev markA18 (d : Fin 6) : Time :=
  if d.val = 0 then 5 else if d.val = 4 then 2 else 7

theorem marks18 (d : Fin 6) : radial18 d →
    (SixInputs.X d).height false (centreA18 d) = 0 ∧
    (SixInputs.X d).height false (markA18 d) = 0 ∧
    (6 : ℤ) ∣ antipodal18 d false (centreA18 d) ∧
    ¬ (6 : ℤ) ∣ antipodal18 d false (markA18 d) := by
  fin_cases d <;> decide

theorem turn18 {a d : Fin 6} (hd : radial18 d) {m : Move60}
    (ok : accept (SixInputs.X a) (SixInputs.X d) m = true) (b : Bool) (x : Time) :
    (6 : ℤ) ∣ antipodal18 d b x -
      signAt (m.frame.rev b) (antipodal18 a (sourceBit m b) (siteAt m b x)) := by
  have q := same_level18 ok b x (x+13) (periodic18 d b hd x)
  unfold signedGap at q
  rw [site_half] at q
  exact q

theorem is_centre18 {e : Bool} {u r : ℤ} (p : (6 : ℤ) ∣ u - signAt e r) :
    (6 : ℤ) ∣ u ↔ (6 : ℤ) ∣ r := by
  cases e <;> simp [signAt,P1827Certificate.signed] at p <;> omega

theorem same_bits18 {e : Bool} {u v r s : ℤ}
    (p : (6 : ℤ) ∣ u - signAt e r) (q : (6 : ℤ) ∣ v - signAt e s) :
    bits18 u v = bits18 r s := by
  have a : (2 : ℤ) ∣ v ↔ (2 : ℤ) ∣ s := by
    cases e <;> simp [signAt,P1827Certificate.signed] at q <;> omega
  have c : (6 : ℤ) ∣ u + 2*v ↔ (6 : ℤ) ∣ r + 2*s := by
    cases e <;> simp [signAt,P1827Certificate.signed] at p q <;> omega
  simp only [bits18,a,c]

/-- Read only one destination A mark, against either possible source bit.
The second difference at 2x−z need not lie on a static pair of colours;
its two *heights* agree by half-periodicity. -/
theorem radial_identity18 {a d : Fin 6} (ha : radial18 a) (hd : radial18 d)
    (h : Mod60.direct (SixInputs.X a) (SixInputs.X d)) : a = d := by
  obtain ⟨m,ok⟩ := h
  let x := centreA18 d
  let z := markA18 d
  obtain ⟨hx,hz,c,n⟩ := marks18 d hd
  have sx := (minority18 ok false x).mp hx
  have sz := (minority18 ok false z).mp hz
  have px := turn18 hd ok false x
  have pz := turn18 hd ok false z
  have cx := (is_centre18 px).mp c
  have nz : ¬ (6 : ℤ) ∣ antipodal18 a (sourceBit m false) (siteAt m false z) :=
    fun p => n ((is_centre18 pz).mpr p)
  have ad := (radial_read18 d false hd x hx).1 c
  have aa := (radial_read18 a (sourceBit m false) ha (siteAt m false x) sx).1 cx
  have vd := (radial_read18 d false hd z hz).2 n
  have va := (radial_read18 a (sourceBit m false) ha (siteAt m false z) sz).2 nz
  have t := same_bits18 pz (turn18 hd ok false (x+x-z))
  rw [site_triple,aa,ad] at t
  have k : d.val - 2 = a.val - 2 := vd.symm.trans (t.trans va)
  unfold radial18 at ha hd
  apply Fin.ext
  omega

end RFT31.OriginalSix.Pilot.FaceBridge
