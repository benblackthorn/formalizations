module

public import Cyc22SquareTenAnchors

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators Classical

namespace Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue

open Cyc22.LengthInterface
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z} {d e : Z} {σ : Signs}

/-- Expression of the scanned column in the span of the two hole characters. -/
@[expose] def ColumnSpan (q : ℂ) (w : Frame.MapKey) (σ : Signs)
    (H : Finset Z) (d e : Z) (u : Ray11) : Prop :=
  ∃ a b : ℂ, ∀ h ∈ H, scan σ (ray q w h) u =
    a * ray q w h (-d) + b * ray q w h (-e)

theorem Sample.point_span (s : Sample q w H Y M N) (hq : IsPrimitiveRoot q 22)
    (cover : Covers M N d e) (room : 1 < H.card) (len : Y.card = 2)
    (i : Z) (hi : i ∈ Y) :
    ColumnSpan q w (signs M N) H d e (ray q w i) := by
  obtain ⟨z,u,v,act,_,rel⟩ := s.restrict hq cover room
    (Finset.singleton_subset_iff.mpr hi) (by rw [Finset.card_singleton,len])
  obtain ⟨j,hj,hz⟩ := act
  rw [Finset.mem_singleton] at hj
  subst j
  refine ⟨u/z i,v/z i,fun h hh => ?_⟩
  have k := rel h hh
  rw [Finset.sum_singleton] at k
  change z i * scan (signs M N) (ray q w h) (ray q w i) = _ at k
  have clearDen (a b : ℂ) : z i*(a/z i*b)=a*b := by
    rw [←mul_assoc,mul_comm (z i),div_mul_cancel₀ a hz]
  apply mul_left_cancel₀ hz
  rw [mul_add,clearDen,clearDen]
  exact k

theorem ColumnSpan.subtract {u v : Ray11} (hu : ColumnSpan q w σ H d e u)
    (hv : ColumnSpan q w σ H d e v) :
    ColumnSpan q w σ H d e (fun t => u t - v t) := by
  obtain ⟨a,b,h⟩ := hu
  obtain ⟨c,f,k⟩ := hv
  refine ⟨a-c,b-f,fun i hi => ?_⟩
  rw [scan_subR,h i hi,k i hi]
  ring

theorem ColumnSpan.triple {f g h u : Ray11}
    (s : ColumnSpan q w σ H d e u) (F : Arm q w H f)
    (G : Arm q w H g) (K : Arm q w H h) : TriZero σ d e f g h u := by
  obtain ⟨a,b,z⟩ := s
  unfold TriZero bracket
  rw [on_holes F σ u z,on_holes G σ u z,on_holes K σ u z]
  ring

/-- The exact first three signed weighted field moments of the actual sign wave. -/
theorem lower_moments (hq : IsPrimitiveRoot q 22) (de : d ≠ e) (size : H.card = 4)
    (s0 : ColumnSpan q w σ H d e (ray q w 0))
    (s1 : ColumnSpan q w σ H d e (ray q w 1)) :
    stop σ d e 0 = 0 ∧ stop σ d e 1 = 0 ∧ stop σ d e 2 = 0 := by
  obtain ⟨a,b,c,l,ab,ac,al,bc,bl,cl,rfl⟩ := Finset.card_eq_four.mp size
  have ha : a ∈ ({a,b,c,l}:Finset Z) := by simp
  have hb : b ∈ ({a,b,c,l}:Finset Z) := by simp
  have hc : c ∈ ({a,b,c,l}:Finset Z) := by simp
  have hl : l ∈ ({a,b,c,l}:Finset Z) := by simp
  have n := wing1_ne ab.symm
  have m := wing2_ne ab.symm ac.symm bc.symm
  have k := wing3_ne ab.symm ac.symm bc.symm al.symm bl.symm cl.symm
  have two : ColumnSpan q w σ {a,b,c,l} d e (span1 q w 0 1) :=
    s1.subtract s0
  have nz : wing1 0 1 ≠ 0 := wing1_ne (by decide)
  have i := triple_zero hq
    (s0.triple (.point ha) (Diff.edge ha hb).arm (second ha hb hc).arm)
    (tune0 hq w a) (tune1 hq w a b) (tune2 hq w a b c) (tune0 hq w 0)
    one_ne_zero n m one_ne_zero (by decide)
  have j := triple_zero hq
    (two.triple (.point ha) (Diff.edge ha hb).arm (second ha hb hc).arm)
    (tune0 hq w a) (tune1 hq w a b) (tune2 hq w a b c) (tune1 hq w 0 1)
    one_ne_zero n m nz (by decide)
  have g := triple_zero hq
    (two.triple (.point ha) (Diff.edge ha hb).arm (third ha hb hc hl).arm)
    (tune0 hq w a) (tune1 hq w a b) (tune3 hq w a b c l) (tune1 hq w 0 1)
    one_ne_zero n k nz (by decide)
  exact ⟨recurrence de i,recurrence de j,last_stop de j g⟩

end Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue
