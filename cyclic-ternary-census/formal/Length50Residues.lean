module

public import CensusStatements
public import NativeCorrelation
import Mathlib.Algebra.GCDMonoid.Finset

public section

namespace Census

private def lagGcd (a b : Word 50) : ℕ :=
  (Finset.univ.erase (0 : ZMod 50)).gcd fun s =>
    let e := errorAt a b s
    e.re.natAbs.gcd e.im.natAbs

private theorem divides_lagGcd (a b : Word 50) (m : ℕ) :
    m ∣ lagGcd a b ↔ congruentLags m a b := by
  simp [lagGcd, congruentLags, Finset.dvd_gcd_iff, Nat.dvd_gcd_iff]

private theorem pair_all_moduli (a b : Word 50) (hp : Pair a b) (m : ℕ) :
    congruentLags m a b := by
  have hi := (TernaryMate.native_iff a b).mpr hp
  intro s hs
  have h : errorAt a b s = 0 := by
    change TernaryMate.lag a s + TernaryMate.lag b s + 2 = (0 : IntegralEisenstein)
    rw [hi s hs, neg_add_cancel]
  simp [h]

private theorem checked :
    residuePairs.all (fun q => lagGcd (digits q.1) (digits q.2) == 12) = true := by
  decide +kernel

theorem fiftyResidues : FiftyResidues := by
  refine ⟨by decide, by decide, ?_⟩
  intro q hq
  have h := beq_iff_eq.mp (List.all_eq_true.mp checked q hq)
  have moduli (m : ℕ) := (divides_lagGcd (digits q.1) (digits q.2) m).symm
  simp only [h] at moduli
  exact ⟨fun hp => (by decide : ¬8 ∣ 12) ((moduli 8).mp (pair_all_moduli _ _ hp 8)), moduli⟩

end Census
