module

public import Order25SpectrumAnnihilator
import Mathlib.Data.Fintype.Card

public section

/- A generalized fixed vector cannot grow linearly.
   Each ordered coordinate takes values in the finite set
   of fifth roots times original coordinates. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open Spectral (Mat Grid)
open LegendrePairs.Order25.Lines (tone)

theorem bounded_linear {Q X Y : Mat} (t : Tagged Q) (hx : Q*X = X+Y)
    (hy : Q*Y = Y) : Y = 0 := by
  have rise (n : ℕ) (i j : Grid) : (Q^n * X) i j = X i j + (n : ℂ) * Y i j := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      obtain ⟨a,k,f⟩ := t i
      have left : tone a * X k j = X i j + Y i j := by rw [← f,hx]; rfl
      have right : tone a * Y k j = Y i j := by rw [← f,hy]
      rw [pow_succ',mul_assoc,f,ih,Nat.cast_succ]
      calc
        _ = tone a * X k j + (n:ℂ) * (tone a * Y k j) := by ring
        _ = _ := by rw [left,right]; ring
  apply Matrix.ext
  intro i j
  change Y i j = 0
  by_contra nz
  have obs (n : ℕ) : ∃ c : F × Grid, X i j + (n:ℂ) * Y i j = tone c.1 * X c.2 j := by
    obtain ⟨a,k,d⟩ := powers t n i
    exact ⟨(a,k),(rise n i j).symm.trans (d X j)⟩
  let size := Fintype.card (F × Grid)
  let pick : Fin (size+1) → F × Grid := fun n => Classical.choose (obs n.val)
  have inj : Function.Injective pick := by
    intro m n same
    have eq : X i j + (m.val:ℂ) * Y i j = X i j + (n.val:ℂ) * Y i j :=
      (Classical.choose_spec (obs m.val)).trans
        ((congrArg (fun c : F × Grid => tone c.1 * X c.2 j) same).trans
          (Classical.choose_spec (obs n.val)).symm)
    have cast : (m.val:ℂ) = n.val := mul_right_cancel₀ nz (add_left_cancel eq)
    exact Fin.ext (Nat.cast_injective cast)
  have impossible := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_fin] at impossible
  exact (Nat.not_succ_le_self size) impossible

theorem drop_one {Q X : Mat} (t : Tagged Q) (zero : (Q-1)*((Q-1)*X) = 0) :
    (Q-1)*X = 0 := by
  rw [sub_mul,one_mul] at zero
  apply bounded_linear (X:=X) t
  · rw [sub_mul,one_mul,add_comm,sub_add_cancel]
  · exact sub_eq_zero.mp zero

theorem no_nilpotent {Q : Mat} (t : Tagged Q) (n : ℕ) (e : (Q-1)^(n+1) = 0) :
    Q = 1 := by
  induction n with
  | zero =>
    rw [Nat.zero_add,pow_one] at e
    exact sub_eq_zero.mp e
  | succ n ih =>
    apply ih
    rw [pow_succ']
    apply drop_one t
    rw [pow_succ',pow_succ'] at e
    exact e

theorem fifth {M : Mat} (t : Tagged M) (spectrum : M.charpoly = fourier) :
    M^5 = 1 :=
  no_nilpotent (powers t 5) 144 (annihilator spectrum)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
