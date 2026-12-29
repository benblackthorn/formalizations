module

public import RFT41LogIdeal
public import RFT41CyclicLagCritical
public import Mathlib.Data.Fintype.BigOperators

public section

/- Positive q on the original time and frequency labels. Use n=22 for the stated family. The
parameter s is arbitrary in R. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

/-- Cyclic group of residue classes modulo the length. -/
abbrev G (n : ℕ) := ZMod n
/-- Separate labels for time positions and frequencies. -/
abbrev Mark (n : ℕ) := G n ⊕ G n
/-- Assignments to the time variables and both kinds of inverse variables. -/
abbrev Triples (n : ℕ) (A : Type*) := Slots (G n) (Mark n) A

variable {n : ℕ} [NeZero n] {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A]

/-- Weighted frame of the coordinate rows and the character rows. -/
@[expose] def fourier (q : ℂ) (u v : G n → R) : Frame R (G n) (Mark n) where
  row := Sum.elim (fun i j => if i = j then 1 else 0) (Labelled.ch R q)
  wt := Sum.elim u v

/-- Fourier frame with time weight minus one and frequency weight one. -/
@[expose] def central (n : ℕ) (q : ℂ) : Frame ℂ (G n) (Mark n) :=
  fourier q (fun _ => -1) (fun _ => 1)

theorem central_balanced (n : ℕ) [NeZero n] (q : ℂ) :
    balanced (central n q) := by
  rw [balanced,Fintype.sum_sum_type]
  change (∑ _ : G n, (-1:ℂ)) + (∑ _ : G n, (1:ℂ)) = 0
  rw [Finset.sum_neg_distrib,neg_add_cancel]

/-- Inverse variable of a time coordinate. -/
@[expose] def timeInv (u : Triples n A) (i : G n) := Y u (.inl i)
/-- Inverse variable of a Fourier mode. -/
@[expose] def freqInv (u : Triples n A) (j : G n) := Y u (.inr j)

theorem time_form (q : ℂ) (x : G n → A) (i : G n) :
    form (central n q) x (.inl i) = x i := by
  rw [form,Finset.sum_eq_single i]
  · simp [central,fourier]
  · intro j _ h
    simp [central,fourier,Ne.symm h]
  · simp

theorem freq_form (q : ℂ) (x : G n → A) (j : G n) :
    form (central n q) x (.inr j) = Labelled.forward q x j := by
  simp [form,central,fourier,Labelled.forward,Labelled.ch]

theorem central_coeff (q : ℂ) (u : Triples n A) (i : G n) :
    coeff (central n q) u i = Labelled.deriv q (timeInv u) (freqInv u) i := by
  let F := central n q
  let summand := fun l => algebraMap ℂ A (F.wt l) * Y u l * algebraMap ℂ A (F.row l i)
  have a : (∑ k, summand (.inl k)) = -timeInv u i := by
    rw [Finset.sum_eq_single i]
    · simp [summand,F,central,fourier,timeInv]
    · intro j _ h
      simp [summand,F,central,fourier,h]
    · simp
  have b : (∑ k, summand (.inr k)) = ∑ k, Labelled.ch A q k i * freqInv u k := by
    apply Finset.sum_congr rfl
    intro j _
    simp [summand,F,central,fourier,Labelled.ch,freqInv,mul_comm]
  change (∑ l, summand l) = _
  rw [Fintype.sum_sum_type,a,b,Labelled.deriv,sub_eq_add_neg,add_comm]

end
end CyclicLocalizationFragment.LogChart
