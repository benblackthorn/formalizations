module

public import Cyc22EraseFourPairRotation
public import Cyc22EraseFourFrames
public import Cyc22TinyPicks

public section

open Cyc22.Shared93 renaming Key → Z

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
open scoped BigOperators Classical
open Cyc22Tiny11

/-- Nonzero squares or nonsquares among the eleven residues. -/
@[expose] def half (s : Bool) : Finset Frame.K :=
  if s then {1,3,4,5,9} else {2,6,7,8,10}

/-- Union of the two Paley halves whose bits differ from the reference. -/
@[expose] def outside (r a b : Bool) : Finset Frame.K :=
  (if a = r then ∅ else half true) ∪ (if b = r then ∅ else half false)

theorem two_cycles : ∀ x : Z, x ≠ 0 →
    ∃ n : Fin 5, x = (4:Z)^n.val * (if Picks.key x ∈ half true then 1 else 2) := by
  decide

theorem bit_rule : ∀ (r a b : Bool) (x : Z),
    (if x = 0 then r else if Picks.key x ∈ half true then a else b) =
      (if Picks.key x ∈ outside r a b then !r else r) := by decide

theorem actual_bits {p : Z → Bool} {c : Z} (rotate : ∀ x : Z, p (4*x+c) = p (x+c))
    (x : Z) : p (x+c) =
      if Picks.key x ∈ outside (p c) (p (1+c)) (p (2+c)) then !(p c) else p c := by
  have all (y : Z) (n : ℕ) : p (4^n*y+c) = p (y+c) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,rotate,ih]
  rw [← bit_rule]
  by_cases h : x = 0
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨n,hn⟩ := two_cycles x h
  have eq := all (if Picks.key x ∈ half true then 1 else 2) n.val
  rw [← hn] at eq
  by_cases e : Picks.key x ∈ half true
  · rw [ite_eq_left e] at eq ⊢
    exact eq
  · rw [ite_eq_right e] at eq ⊢
    exact eq

theorem two_sides : ∀ r a b : Bool,
    2 ≤ min (11 - (outside r a b).card) (outside r a b).card →
    ∃ s : Bool, outside r a b = half s := by decide

/-- Translation of a Paley layer by the selected field element. -/
@[expose] def shift (c : Z) (T : Finset Frame.K) : Finset Frame.K :=
  T.image (Frame.aff (Picks.key c,0))

theorem shift_card (c : Z) (T : Finset Frame.K) : (shift c T).card = T.card :=
  Finset.card_image_of_injective _ (Frame.affine_inj _)

theorem shift_read (c x : Z) (T : Finset Frame.K)
  : Picks.key (x+c) ∈ shift c T ↔ Picks.key x ∈ T := by
  have eq : Picks.key (x+c) = Frame.aff (Picks.key c,0) (Picks.key x) := by
    change x+c = c + (1:Z) * x
    rw [one_mul,add_comm]
  rw [eq]
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
    exact Frame.affine_inj (Picks.key c,0) e ▸ hy
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,rfl⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Paley
end
