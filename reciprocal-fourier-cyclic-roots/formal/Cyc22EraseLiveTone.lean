module

public import Cyc22EraseLiveSlope
public import Cyc22EraseLiveOrbit

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (layer component shortWave)
open Split.Dyad (chi chi_add chi_mul)

variable {q : ℂ} {I : Type} {w : I → ℂ} {f : ℂ → Key}

open Cyc22.Shared93 renaming cyclic → full_turn

/-- Character sum over the chosen support with the supplied coefficients. -/
@[expose] def tone (q : ℂ) (M : Finset Key) (t : Key → ℂ) (x : Key) :=
  ∑ k ∈ M, chi q (x*k)*t k

theorem shorten (hq : IsPrimitiveRoot q 22) (M : Finset Key) (t : Key → ℂ)
    (i : Key) (hi : i ∈ M) (x : Key) :
    tone q M t (x+1) - chi q i * tone q M t x =
      tone q (M.erase i) (fun k => (chi q k - chi q i)*t k) x := by
  unfold tone
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ M, chi q (x*k) * ((chi q k - chi q i)*t k) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [add_mul, one_mul, chi_add hq]
      ring
    _ = _ := by
      rw [← Finset.add_sum_erase M (fun k => chi q (x*k) * ((chi q k - chi q i)*t k)) hi,
        sub_self, zero_mul, mul_zero, zero_add]

theorem low_modes (hq : IsPrimitiveRoot q 22) (s : Shadow (q^12) w f)
    (n : ℕ) (M : Finset Key) (t : Key → ℂ) (size : M.card = n)
    (inL : ∀ x, tone q M t x ∈ lattice (q^12) w) :
    Low n (fun x => f (tone q M t x)) := by
  induction n generalizing M t with
  | zero =>
    have empty := Finset.card_eq_zero.mp size
    intro j _
    simp [mu, tone, empty, s.mark.zero]
  | succ n ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < M.card by rw [size]; exact Nat.zero_lt_succ _)
    have next : (M.erase i).card = n := by
      rw [Finset.card_erase_of_mem hi, size, Nat.add_sub_cancel]
    let r := fun k => (chi q k - chi q i)*t k
    have lifted (x : Key) : chi q i * tone q M t x ∈ lattice (q^12) w :=
      (closed (full_turn hq) w).power (inL x) i.val
    have terms (x : Key) : tone q (M.erase i) r x ∈ lattice (q^12) w := by
      dsimp only [r]
      rw [← shorten hq M t i hi x]
      exact (lattice (q^12) w).sub_mem (inL _) (lifted _)
    have eqn : diff (fun x => f (tone q M t x)) =
        fun x => f (tone q (M.erase i) r x) := by
      funext x
      dsimp only [r, diff]
      rw [← shorten hq M t i hi x, s.mark.sub (inL (x+1)) (lifted x)]
      exact congrArg (f (tone q M t (x+1)) - ·)
        (s.rotate _ (inL x) i.val).symm
    apply integrate
    rw [eqn]
    exact ih (M.erase i) r next terms

theorem component_modes {R C : Finset G} {h v : G → ℂ} (hq : IsPrimitiveRoot q 22)
    (line : Lines q R C h v) (b : Bool) (x : Key) :
    shortWave q (component v b) x = tone q (layer C b) (component v b) x := by
  have mem := Split.present (A := R) line.2.1 line.2.2.2
  calc
    _ = ∑ i : Key, chi q (x*i) * component v b i := by
      unfold shortWave
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (congrArg (fun α => α * component v b i) (chi_mul hq x i)).symm
    _ = _ := by
      symm
      unfold tone
      apply Finset.sum_subset (Finset.subset_univ (layer C b))
      intro i _ off
      rw [Split.on_bit mem b i off, mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
