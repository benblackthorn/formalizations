module

public import Cyc22EraseLiveTernHolding

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer component in_layer)
open Split.Dyad (chi chi_add)
open Deck (Roll Suit Fields spin value residue read_add read_spin)

variable {X Y : Finset G} {q : ℂ} {P R : Three} {I H : Suit}

/-- Sum of two convolutions of paired focus arrays. -/
@[expose] def cancellation (P R : Three) (I H : Suit) : Roll :=
  spin (focusR P.adj I P.c) (focusR R.neg H (-P.c)) +
    spin (focusR P.adj I 1) (focusR R.neg H (-1))

/-- Disjoint suits and nonvanishing witnesses with identically zero cancellation array. -/
abbrev Failure (P R : Three) (I H : Suit) : Prop :=
  P.Proper ∧ H.Proper ∧ (∀ x ∈ I.keys, x ∉ H.keys) ∧
    (∃ r : Key, r ≠ 0 ∧ (axis (residue r) R.neg H).a ≠ 0) ∧
    (∃ r : Key, r ≠ 0 ∧ focus (residue r) P.adj I P.c ≠ 0) ∧
    ∀ k, cancellation P R I H k = 0

theorem signed_pair (hq : IsPrimitiveRoot q 22) (fail : Failure P R I H) :
    facePair (chi q) P R I H = 0 := by
  have z : cancellation P R I H = 0 := funext fail.2.2.2.2.2
  have e : value (chi q) (cancellation P R I H) = 0 := by rw [z,read_zero]
  simp only [cancellation,read_add,read_spin (chi_add hq),read_focus (chi_add hq)] at e
  exact e

theorem failed (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (rows : Rows X P R) (slots : Fields Y I H) (fail : Failure P R I H) : False := by
  obtain ⟨h,w,line⟩ := live.2.2.2
  have pair := signed_pair hq fail
  obtain ⟨proper,good,sep,minor,spot,_⟩ := fail
  have apartIH : Disjoint I.keys H.keys := Finset.disjoint_left.mpr (fun x => sep x)
  have link := linked hq line rows slots proper apartIH
  have test := holds hq line rows slots good pair (pivot_axis hq minor)
  have both : P.c ∈ layer X false := by
    have mem : P.c ∈ Split.paired X := by
      rw [rows.doubles]
      change P.c ∈ P.keys
      simp [Three.keys]
    exact (Finset.mem_inter.mp mem).1
  have nz : component h false P.c ≠ 0 := by
    erw [in_layer] at both
    exact (line.1 _).mpr both
  apply mul_ne_zero (pivot_focus hq spot) nz
  calc
    _ = (focus (chi q) P.adj I P.c * (component h false P.c + component h true P.c) +
         focus (chi q) P.adj I 1 * component h true 1) -
        (component h true 1 * focus (chi q) P.adj I 1 +
         component h true P.c * focus (chi q) P.adj I P.c) := by ring
    _ = _ := by rw [test,link,sub_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
