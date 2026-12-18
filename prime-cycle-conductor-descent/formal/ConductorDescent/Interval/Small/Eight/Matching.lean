module

public import ConductorDescent.Interval.Small.Eight.Weights
public import ConductorDescent.Interval.Small.Eight.Shifts

/-!
# Opposite readings at both resolutions
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]
variable {k : ℕ} {A B : G → ℂ} {ξ : ℂ}
open Boundary SmallNorm
open NineSites (probeWeight)

namespace Chart

variable (C : Chart G Q)

omit [Fintype Q] in
theorem fourth : C.T.a * C.T.b ≠ 1 := by
  intro eq
  have h := C.T.next false true
  have v : C.T.e (false,true) = C.T.a := by
    simpa only [C.T.base,one_mul,Bool.not_false] using (C.T.up false false).symm
  rw [v,eq] at h
  have u := C.T.e.injective (C.T.base.trans h)
  exact Bool.false_ne_true (congrArg Prod.fst u)

omit [Fintype Q] in
theorem four :
    (univ.filter fun x => C.π x = C.T.b ∨ C.π x = C.T.a * C.T.b).card = 4 := by
  have sep : C.T.b ≠ C.T.a * C.T.b := by
    intro eq
    exact C.T.left (mul_right_cancel (eq.symm.trans (one_mul C.T.b).symm))
  rw [filter_or,card_union_of_disjoint]
  · exact congrArg₂ Nat.add (C.two _) (C.two _)
  · rw [disjoint_left]
    exact fun _ h r => sep ((mem_filter.mp h).2.symm.trans (mem_filter.mp r).2)

omit [Fintype Q] in
theorem matching (h : IsPrimitiveRoot ξ 105) (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 8) (pair : (A,B) ∈ legendrePairs k G)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1)
    (s : Letters ξ A) (u : Letters ξ B) :
    let x := C.index s.site s.hn
    let y := C.index u.site u.hn
    x.coarse = -y.coarse ∧ x.fine C.T.cyc = -y.fine C.T.cyc := by
  have both := total h ho least size pair sa sb s u
  have across := both (fun x => C.π x = C.T.b ∨ C.π x = C.T.a * C.T.b)
    (by rw [map_one]; exact not_or.mpr ⟨C.T.right.symm,C.fourth.symm⟩)
    _ _ (C.between s.site s.hn) (C.between u.site u.hn)
  have a := both (fun x => C.π x = C.T.a) (by rw [map_one]; exact C.T.left.symm)
    _ _ (C.vertical s.site s.hn) (C.vertical u.site u.hn)
  have b := both (fun x => C.π x = C.T.b) (by rw [map_one]; exact C.T.right.symm)
    _ _ (C.horizontal s.site s.hn) (C.horizontal u.site u.hn)
  rw [C.four] at across
  have two := C.two
  unfold population at two
  rw [two] at a b
  dsimp only
  rw [fine_read,fine_read,coarse_read,coarse_read]
  norm_num at across a b
  have i : (C.index s.site s.hn).n = s.n := rfl
  have j : (C.index u.site u.hn).n = u.n := rfl
  rw [i,j]
  constructor <;> linarith only [across,a,b]

end Chart

end ConductorDescent.Interval.Small.EightSites
