module

public import Cyc22EraseLiveThreeSums

public section

/- A shared center does not by itself determine either triple.
   Equal e₂ gives equal squared e₃, not equal e₃. Keep that sign. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem sqrule {t : Triad} (sep : Separate t) :
    (r t)^2 = if p t ∈ Half.squares then 4*(p t)^3 else 0 := by
  have ct : mass (core t)=0 := centered t
  have st := keep_separate sep (mean t)
  have f : ∀ i j : Axis, i ≠ j → i ≠ -(i+j) → j ≠ -(i+j) →
      (e3 (i,j,-(i+j)))^2 = if e2 (i,j,-(i+j)) ∈ Half.squares
        then 4*(e2 (i,j,-(i+j)))^3 else 0 := by decide
  change Separate (core t) at st
  unfold p r
  generalize core t = u at ct st ⊢
  obtain ⟨a,b,c⟩ := u
  have eq : c = -(a+b) := by
    calc
      _ = mass (a,b,c)-(a+b) := by simp only [mass]; ring
      _ = _ := by rw [ct,zero_sub]
  subst c
  exact f _ _ st.1 st.2.1 st.2.2

/-- Monic cubic vanishing at the three selected residues. -/
@[expose] def roots (t : Triad) (x : Axis) := (x-t.1)*(x-t.2.1)*(x-t.2.2)

theorem root_read (t : Triad) (x : Axis) :
    roots t x = (x-mean t)^3 + p t*(x-mean t) - r t := by
  have h : mass (core t)=0 := centered t
  calc
    _ = (x-mean t)^3 - mass (core t)*(x-mean t)^2 +
        p t*(x-mean t) - r t := by
      simp only [roots,p,r,e2,e3,core,center,mass]
      ring
    _ = _ := by rw [h,zero_mul,sub_zero]

theorem same_keys {t s : Triad} (e : mass t=mass s) (f : p t=p s) (g : r t=r s) :
    Triple.triple t ⊆ Triple.triple s := by
  have hit (u : Triad) (x : Axis) : x ∈ Triple.triple u ↔ roots u x = 0 := by
    simp only [Triple.triple,Finset.mem_insert,Finset.mem_singleton,roots,mul_eq_zero,
      sub_eq_zero,or_assoc]
  intro i hi
  rw [hit,root_read] at hi ⊢
  rw [show mean t=mean s by unfold mean; rw [e],f,g] at hi
  exact hi

theorem same_conflict {M : Finset Axis} {t s : Triad} (st : Separate t) (ss : Separate s)
    (over : (Triple.triple t ∩ Triple.triple s).card ≤ 1)
    (e : mass t=mass s) (f : p t=p s)
    (e3law : ef M*r t + fe M*r s=0) (forms : ef M ≠ fe M) : False := by
  have sq : (r t)^2=(r s)^2 := by rw [sqrule st,sqrule ss,f]
  have same : r t=r s := by
    have pro : (r t-r s)*(r t+r s) = 0 := by
      calc
        _ = (r t)^2-(r s)^2 := by ring
        _ = _ := sub_eq_zero.mpr sq
    rcases mul_eq_zero.mp pro with a|a
    · exact sub_eq_zero.mp a
    have b : r t = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr forms)
      calc
        _ = ef M*r t + fe M*r s - fe M*(r t+r s) := by ring
        _ = 0 := by rw [e3law,a,mul_zero,sub_zero]
    rw [b,zero_add] at a
    exact b.trans a.symm
  have sub := same_keys e f same
  have eq : Triple.triple t ∩ Triple.triple s = Triple.triple t := by
    ext i
    exact ⟨fun g => (Finset.mem_inter.mp g).1,fun g => Finset.mem_inter.mpr ⟨g,sub g⟩⟩
  rw [eq,Parity.three_card st] at over
  exact (by decide : ¬ (3:ℕ) ≤ 1) over

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
