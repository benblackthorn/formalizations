module

public import Cyc22EraseLiveTwinOutside

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (component layer)
open Split.Dyad (chi chi_add)
open Split.Trace (stripe)
open Deck (Suit Fields Roll spin read_add read_spin)
open Tern (Three Four dot isolate joint pack at_dot Uniform flat focusR read_focus)

variable {q : ℂ} {X Y : Finset G} {I H : Suit} {a : Row} {h w : G → ℂ}
    {x y : Key} {T : Three}

/-- Sum of convolutions pairing reflection arrays with focus arrays. -/
@[expose] def charge (a : Row) (I H : Suit) (T : Three) (x y : Key) : Roll :=
  spin (reflectR a I H x) (focusR T.neg H (-x)) +
  spin (reflectR a I H y) (focusR T.neg H (-y))

/-- Gap decomposition with disjoint suits, nonuniform focus and vanishing charge. -/
abbrev DoubleGap (a : Row) (I H : Suit) (x y : Key) (T : Three) : Prop :=
  ShortGap a x ∧ y ∈ a.m.keys ∧ Slice (a.r.keys ∪ a.m.keys) T x y ∧
  (∀ i ∈ I.keys, i ∉ H.keys) ∧ ¬ Uniform (focusR T.neg H (-x)) ∧
  ∀ k, charge a I H T x y k = 0

theorem holes (line : Lines q X Y h w) (slots : Fields Y I H) (f : I.Proper)
    (sep : ∀ i ∈ I.keys, i ∉ H.keys) (l : Four ℂ) :
    joint I H (pack I (component w true)) l = 0 := by
  have present := Split.present (A := X) line.2.1 line.2.2.2
  have off (i : Key) (skip : i ∉ I.keys) : component w true i = 0 := by
    rw [← slots.1] at skip
    exact Split.on_bit present true i skip
  rw [← isolate I H f _ l off]
  have empty (i : Key) (mem : i ∈ H.keys) : component w true i = 0 :=
    off i (fun h => sep i h mem)
  unfold Tern.dot
  erw [empty H.a (by simp [Suit.keys]),empty H.b (by simp [Suit.keys]),
    empty H.c (by simp [Suit.keys]),empty H.d (by simp [Suit.keys])]
  ring

theorem signed_charge (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    (good : Pivot a I H) (z : ∀ k, charge a I H T x y k = 0) :
    pairWave q w (true,x) * spot (chi q) H T x +
      pairWave q w (true,y) * spot (chi q) H T y = 0 := by
  have cut := vanish_roll (q := q) (p := charge a I H T x y) z
  simp only [charge,read_add,read_spin (chi_add hq),reflect_image (chi_add hq),
    read_focus (chi_add hq)] at cut
  have v := actual_pivot hq line sh slots f good
  refine (mul_eq_zero.mp ?_).resolve_right v
  calc
    _ = (pairWave q w (true,x) * (vector (chi q) a I H).a) * spot (chi q) H T x +
        (pairWave q w (true,y) * (vector (chi q) a I H).a) * spot (chi q) H T y := by ring
    _ = (reflect (chi q) a I H x * spot (chi q) H T x +
         reflect (chi q) a I H y * spot (chi q) H T y) *
         (pack I (component w true)).a := by
      rw [← signed_value hq line sh slots f good x,← signed_value hq line sh slots f good y]
      ring
    _ = 0 := (congrArg (· * (pack I (component w true)).a) cut).trans (zero_mul _)

theorem missing_both (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (sh : Shape X a) (slots : Fields Y I H) (f : I.Proper)
    (good : Pivot a I H) (bad : DoubleGap a I H x y T) : False := by
  obtain ⟨miss,mid,test,sep,nonzero,z⟩ := bad
  have nz : spot (chi q) H T x ≠ 0 := fun zero =>
    nonzero (flat hq _ ((read_focus (chi_add hq) T.neg H (-x)).trans zero))
  have g : Slice (layer Xᶜ false) T x y := by rw [(regions sh).2]; exact test
  have e := slice hq line slots f g
  dsimp only at e
  rw [holes line slots f sep,mul_zero,at_mid hq line sh slots f mid,
    at_dot hq f line slots] at e
  have b := signed_charge hq line sh slots f good z
  apply mul_ne_zero (absent line sh miss) nz
  rw [signed_gap hq]
  calc
    _ = (stripe q w true false x * spot (chi q) H T x +
          (2*pairWave q w (true,y)) * spot (chi q) H T y) -
        2*(pairWave q w (true,x)*spot (chi q) H T x +
          pairWave q w (true,y)*spot (chi q) H T y) := by ring
    _ = _ := by rw [b,mul_zero,sub_zero]; exact e.symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
