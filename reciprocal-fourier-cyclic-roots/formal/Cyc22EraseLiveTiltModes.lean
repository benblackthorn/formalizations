module

public import Cyc22EraseLiveJet
public import Cyc22EraseLiveTilt
public import Cyc22EraseLiveSigned

public section

open Cyc22.Shared93 renaming cyclic → full_turn

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators Classical
open Split (layer component)
open Split.Dyad (chi)

variable {I : Type} {w : I → ℂ} {q : ℂ} {f g : ℂ → Key}

theorem tilt_modes (hq : IsPrimitiveRoot q 22) (sh : Jet (q^12) w f g)
    (n : ℕ) (M : Finset Key) (t : Key → ℂ) (size : M.card = n)
    (inL : ∀ x, tone q M t x ∈ lattice (q^12) w) :
    Tilt n (keySum M) (fun x => f (tone q M t x)) (fun x => g (tone q M t x)) := by
  induction n generalizing M t with
  | zero =>
    have e := Finset.card_eq_zero.mp size
    constructor
    · intro j _
      simp [mu,tone,e,sh.next.zero]
    · intro j _
      exact ⟨0,by simp [keySum,e],by simp [mu,tone,e,sh.next.zero]⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < M.card by rw [size]; exact Nat.zero_lt_succ _)
    have next : (M.erase i).card = n := by
      rw [Finset.card_erase_of_mem hi,size,Nat.add_sub_cancel]
    let r := fun k => (chi q k - chi q i)*t k
    have lifted (x : Key) : chi q i * tone q M t x ∈ lattice (q^12) w :=
      (closed (full_turn hq) w).power (inL x) i.val
    have terms (x : Key) : tone q (M.erase i) r x ∈ lattice (q^12) w := by
      dsimp only [r]
      rw [← shorten hq M t i hi x]
      exact (lattice (q^12) w).sub_mem (inL _) (lifted _)
    let a := fun x => f (tone q M t x)
    let b := fun x => g (tone q M t x)
    have reduced : (fun x => f (tone q (M.erase i) r x)) = diff a := by
      funext x
      dsimp only [r]
      rw [← shorten hq M t i hi x, sh.plain.mark.sub (inL (x+1)) (lifted x)]
      exact congrArg (f (tone q M t (x+1)) - ·) (sh.plain.rotate _ (inL x) i.val)
    have corrected : (fun x => g (tone q (M.erase i) r x)) =
        fun x => diff b x - i*a x := by
      funext x
      have cast : ∀ y : Key, (y.val : Key) = y := by decide
      have move : g (chi q i * tone q M t x) = b x + i*a x := by
        have step := sh.shear _ (inL x) i.val
        rw [cast i] at step
        exact step
      dsimp only [r]
      rw [← shorten hq M t i hi x,sh.next.sub (inL (x+1)) (lifted x),move]
      change b (x+1) - (b x + i*a x) = b (x+1) - b x - i*a x
      ring
    have sum : keySum M = i + keySum (M.erase i) :=
      (Finset.add_sum_erase M (fun k => k) hi).symm
    have prior := ih (M.erase i) r next terms
    rw [reduced,corrected] at prior
    rw [sum]
    exact develop (low_modes hq sh.plain _ M t size inL) prior

theorem tilt_signal {X Y : Finset G} {h v : G → ℂ} (hq : IsPrimitiveRoot q 22)
    (line : Lines q X Y h v) (sh : Jet (q^12) (pairWave q v) f g)
    (b : Bool) (n : ℕ) (size : (layer Y b).card = n) :
    Tilt n (keySum (layer Y b)) (fun x => f (pairWave q v (b,x)))
      (fun x => g (pairWave q v (b,x))) := by
  have at_x (x : Key) :
      pairWave q v (b,x) = tone q (layer Y b) (component v b) x :=
    component_modes hq line b x
  have inside (x : Key) : tone q (layer Y b) (component v b) x ∈
      lattice (q^12) (pairWave q v) := by
    rw [← at_x]
    exact basic _ _ _
  simp only [at_x]
  exact tilt_modes hq sh n _ _ size inside

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
