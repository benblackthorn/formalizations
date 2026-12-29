module

public import Cyc22EraseFourAffineMoments

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Three points augmented by a final zero. -/
@[expose] def tags (x y z : F) : Points F := ⟨x,y,z,0⟩

/-- Avoidance of zero, one and two specified field elements. -/
abbrev Away (x y a : F) : Prop := a ≠ 0 ∧ a ≠ 1 ∧ a ≠ x ∧ a ≠ y

/-- Pairwise separation of the five labels from each other, zero and one. -/
abbrev Clean (x y a b d : F) : Prop :=
  x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y ∧
  Away x y a ∧ Away x y b ∧ Away x y d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d

/-- Equal-sum separated triples producing a bad collision. -/
abbrev Failure (x y a b d : F) :=
  Clean x y a b d ∧ 1+x+y = a+b+d ∧ Bad (tags 1 x y) (tags a b d)

variable {p : LayerPair} {c a b d v j l : Key}

theorem original_clean (i : Slots p c a b d) (h : Slots p.swap c v j l)
    (T : Key → F) (z : T c = 0) (o : T v = 1) (inj : Function.Injective T) :
    Clean (T j) (T l) (T a) (T b) (T d) := by
  have sep {m n : Key} (mn : m ≠ n) : T m ≠ T n := fun e => mn (inj e)
  have nz {m : Key} (mc : m ≠ c) : T m ≠ 0 := fun e => sep mc (e.trans z.symm)
  have no {m : Key} (mv : m ≠ v) : T m ≠ 1 := fun e => sep mv (e.trans o.symm)
  have away (x : Key) (in₂ : x ∈ p.2) (out : x ∉ p.1) :
      Away (T j) (T l) (T x) := by
    have diff {w : Key} (nw : w ∉ p.2) : x ≠ w := fun eq => nw (eq ▸ in₂)
    have xc : x ≠ c := fun eq => out (eq.symm ▸ i.common)
    exact ⟨nz xc,no (diff h.na),sep (diff h.nb),sep (diff h.nd)⟩
  have j0 : j ≠ c := fun e => h.nb (e.symm ▸ h.common)
  have l0 : l ≠ c := fun e => h.nd (e.symm ▸ h.common)
  exact ⟨nz j0,no h.ab.symm,nz l0,no h.ad.symm,sep h.bd,
    away a (by simp [i.short]) i.na,away b (by simp [i.short]) i.nb,
    away d (by simp [i.short]) i.nd,sep i.ab,sep i.ad,sep i.bd⟩

/-- Only after proving the exact intersection at c do we replace c by
zero and the first exclusive key on the chosen arm by one. -/
theorem normalized (i : Slots p c a b d) (h : Slots p.swap c v j l)
    (eq : (labels v j l c).sum = (labels a b d c).sum)
    (bad : Bad (labels v j l c) (labels a b d c)) :
    ∃ x y s t u, Failure x y s t u := by
  have vc : v ≠ c := fun e => h.na (e.symm ▸ h.common)
  obtain ⟨r,z,o,inj⟩ := normal c v vc
  let T := relative c r
  have left_eq : adjusted (c.val:F) r (labels v j l c) = tags 1 (T j) (T l) := by
    change (⟨relative c r v,T j,T l,relative c r c⟩ : Points F) = _
    rw [o,z]
    rfl
  have right_eq : adjusted (c.val:F) r (labels a b d c) = tags (T a) (T b) (T d) := by
    change (⟨T a,T b,T d,relative c r c⟩ : Points F) = _
    rw [z]
    rfl
  refine ⟨T j,T l,T a,T b,T d,original_clean i h T z o inj,?_,?_⟩
  · have f : (tags 1 (T j) (T l)).sum = (tags (T a) (T b) (T d)).sum := by
      rw [← left_eq, ← right_eq,adjust_sum,adjust_sum,eq]
    simpa only [tags,Points.sum,add_zero] using f
  · rw [← left_eq, ← right_eq]
    exact adjust_bad _ _ bad

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
