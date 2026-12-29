module

public import RFT31OriginalSixReading
public import RFT31FaceTable
public import RFT31OriginalSixData

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

/-- Enumeration of the two groups of blocks by eighteen indices. -/
@[expose] def serial18 : Blocks ≃ Target where
  toFun := number18
  invFun := address18
  left_inv := by
    intro k
    cases k with
    | inl j => simp [number18,address18,j.isLt]
    | inr i =>
      have e : ¬ 12 + i.val < 12 := by omega
      simp [number18,address18,e]
  right_inv := by
    intro j
    unfold address18
    split
    · rfl
    · apply Fin.ext
      change 12 + (j.val - 12) = j.val
      omega

theorem extra_exact : candidate18.extra = SixInputs.X := rfl

theorem literally_picked (k : Blocks) :
    candidate18.target (serial18 k) = Mod60.input candidate18 (pick k) := by
  change selected18 (serial18.symm (serial18 k)) = _
  rw [serial18.symm_apply_apply]; cases k <;> rfl

theorem indexed_narrow (i : Fin 29) : Mod60.narrow (Mod60.indexedStart i) := by
  intro b j
  let p := Finite29.AnchorSlot.word i b
  let a := p / 9 ^ j.val % 9
  have ha : a < 9 := Nat.mod_lt _ (by decide)
  change (-1 : ℤ) ≤ ((a/3 : ℕ) : ℤ) - 1 ∧
    ((a/3 : ℕ) : ℤ) - 1 ≤ (-1 : ℤ) + ((2 : ℕ) : ℤ)
  omega

theorem read_width {d w : ℕ} {h β v : ℤ} (hd : reads d h β w v) :
    β ≤ h ∧ h ≤ β + ((2 : ℕ) : ℤ) := by
  unfold reads at hd
  omega

theorem extra_narrow (i : Fin 6) : Mod60.narrow (SixInputs.X i) := by
  intro b j
  have h := digits_at i b (index j)
  rw [index.symm_apply_apply] at h
  exact read_width h

theorem target_narrow (j : Target) : Mod60.narrow (candidate18.target j) := by
  change Mod60.narrow (selected18 (serial18.symm j))
  cases serial18.symm j with
  | inl k => exact indexed_narrow (Action.leader k)
  | inr i => exact extra_narrow i

/-- Move with zero shift, no reflection and the plain time frame. -/
def stay60 : Mod60.Move60 := ⟨0,false,Action.plainFrame⟩

theorem stay_accepted (X : Mod60.Digits) : Mod60.accept X X stay60 = true := by
  unfold Mod60.accept
  apply decide_eq_true
  intro b j
  change (60 : ℤ) ∣ Mod60.baseDigit X b j -
    (Mod60.digit X (Mod60.shift stay60) b (0 + (1 : NinthRoster.Time)*j) -
      Mod60.digit X (Mod60.shift stay60) b 0)
  rw [show Mod60.shift stay60 = 12 by decide,one_mul,zero_add]
  unfold Mod60.baseDigit
  rw [sub_self]
  exact dvd_zero _

/-- Exactly the last two fields of Displayed.table. No assertion here
about covering all 29 old inputs, samples or separation. -/
theorem representative_fields :
    (∀ j, Mod60.narrow (candidate18.target j)) ∧
    ∃ e : Blocks ≃ Target, e (.inl 0) = candidate18.opposite ∧
      ∀ k, ∃ m : Mod60.Move60,
        Mod60.accept (Mod60.input candidate18 (pick k)) (candidate18.target (e k)) m = true := by
  refine ⟨target_narrow, serial18, rfl, ?_⟩
  intro k
  refine ⟨stay60, ?_⟩
  rw [literally_picked]
  exact stay_accepted _

end RFT31.OriginalSix.Pilot.FaceBridge
