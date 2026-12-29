module

public import Cyc22EraseFourWidePlus

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ} {r k : Bool} {w : MapKey} {p : LayerPair} {f : G → ℂ}

/-- Transform multiplied by the wave at the negative argument. -/
@[expose] def reflectFt (q : ℂ) (w : MapKey) (a : Line) : Line :=
  fun i => Sound.wave q w (-i) * ft q w a i

theorem reflect_ft (hq : IsPrimitiveRoot q 22) (w : MapKey) (a : Line) (t : F) :
    ft q w (reflectFt q w a) t = 11 * a (1-t) := by
  calc
    _ = Sound.back q w (ft q w a) (1-t) := by
      change (∑ i : F, Sound.wave q w (-i) * ft q w a i * Sound.wave q w (t*i)) = _
      unfold Sound.back
      apply Finset.sum_congr rfl
      intro i _
      rw [show i * -(1-t) = -i + t*i by ring, wave_add hq]
      ring
    _ = _ := back_ft hq w a _

theorem reflect_inj_zero (hq : IsPrimitiveRoot q 22) {a : Line}
    (h : ∀ i, reflectFt q w a i = 0) (t : F) : a t = 0 := by
  have s := reflect_ft hq w a (1-t)
  rw [sub_sub_cancel] at s
  have e : (11 : ℂ) * a t = 0 := by
    rw [← s]
    simp [ft, h]
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

theorem ft_sum (q : ℂ) (w : MapKey) (a b : Line) (i : F) :
    ft q w (fun x => a x + b x) i = ft q w a i + ft q w b i := by
  simp only [ft, add_mul, Finset.sum_add_distrib]

theorem ft_sub (q : ℂ) (w : MapKey) (a b : Line) (i : F) :
    ft q w (fun x => a x - b x) i = ft q w a i - ft q w b i := by
  simp only [ft, sub_mul, Finset.sum_sub_distrib]

theorem minus_rows (h : Null q (put k p.swap) (wider r false w) f) (t : Key) :
    (t ∈ (row false).1 → rowPart k w f r (fld t) = 0) ∧
    (t ∉ (row false).2 → rowPart k w f (!r) (fld t) = 0) := by
  constructor
  · intro ht
    have out : Split.tag r (aff w t) ∉ wider r false w :=
      fun hin => (wide_long _ _ _ _).mp hin ht
    change sign r k * f (Split.tag r (aff w t)) = 0
    rw [h.off _ out, mul_zero]
  · intro ht
    have out : Split.tag (!r) (aff w t) ∉ wider r false w :=
      fun hin => ht ((wide_short _ _ _ _).mp hin)
    change sign (!r) k * f (Split.tag (!r) (aff w t)) = 0
    rw [h.off _ out, mul_zero]

theorem reflect_equal (hq : IsPrimitiveRoot q 22)
    (h : Null q (put k p.swap) (wider r false w) f)
    (t : F) (ne : t ≠ 1) :
    let a := rowPart k w f r
    let b := rowPart k w f (!r)
    ft q w (reflectFt q w (fun x => b x-a x)) t =
      X t * ft q w (reflectFt q w (fun x => a x+b x)) t := by
  dsimp only
  rw [reflect_ft hq, reflect_ft hq]
  have test : ∀ x : Key, fld x ≠ 0 →
      (x ∈ (row false).1 ∧ x ∉ (row false).2) ∨
      (x ∈ (row false).1 ∧ chi (1-fld x) = 1) ∨
      (x ∉ (row false).2 ∧ chi (1-fld x) = -1) := by decide
  have nd : (1:F)-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have e := minus_rows h (1-t : F)
  have backt : 1 - fld (1-t : F) = t := sub_sub_cancel _ _
  rcases test (1-t : F) nd with ⟨m,n⟩ | ⟨m,c⟩ | ⟨n,c⟩
  · erw [e.1 m, e.2 n]; ring
  · rw [backt] at c
    have d : X t = 1 := by simp [X,c]
    erw [e.1 m, d]; ring
  · rw [backt] at c
    have d : X t = -1 := by simp [X,c]
    erw [e.2 n, d]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
