module

public import ConductorDescent.Interval.Peak.Eigen
public import ConductorDescent.Interval.Peak.Readings
import Mathlib.Tactic.Linarith

/-!
# A frequency on an orbit of a left translation
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

namespace Setup

variable {k : Bool → Bool → G → ℝ}

/-- Complex functions on the two copies of the time group. -/
abbrev Vec (G : Type u) := Bool × G → ℂ

/-- Simultaneous left translation on both blocks. -/
def turn (g : G) (v : Vec G) : Vec G := fun x => v (x.1,g*x.2)

private theorem move (v : Vec G) (g : G) :
    block k *ᵥ turn g v = turn g (block k *ᵥ v) := by
  funext x
  let r := (Equiv.refl Bool).prodCongr (Equiv.mulLeft g)
  have e := Equiv.sum_comp r (fun y => block k (x.1,g*x.2) y * v y)
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro y _
  simp [r,turn,block,mul_assoc,Prod.map]

private theorem distinct (h : Setup k) {r : ℝ} (gt : 2 < r) {v : Vec G}
    (nz : v ≠ 0) (ev : block k *ᵥ v = r • v) :
    ∃ g : G, ∃ x : Bool × G, turn g v x ≠ v x := by
  by_contra! bad
  have eq (i : Bool) (g : G) : v (i,g) = v (i,1) := by
    simpa [turn] using bad g (i,1)
  have both (x : Bool × G) : r • v x = v (true,1) + v (false,1) := by
    have e := congrFun ev x
    change _ = r • v x at e
    rw [← e,mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [eq,← sum_mul,h.row,one_mul]
  have A := both (true,1)
  have B := both (false,1)
  have same : v (true,1) = v (false,1) := by
    exact smul_right_injective ℂ (show r ≠ 0 by linarith) (A.trans B.symm)
  have emp : v (true,1) = 0 := by
    have id : (r-2) • v (true,1) = 0 := by
      rw [sub_smul,A,← same,two_smul ℝ,sub_self]
    exact (smul_eq_zero.mp id).resolve_left (sub_ne_zero.mpr gt.ne')
  apply nz
  funext x
  rcases x with ⟨i,g⟩
  rw [eq]
  cases i
  · exact same.symm.trans emp
  exact emp

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- Transform just along one translation orbit. -/
noncomputable def mode (f : A → G) (χ : AddChar A ℂ) (v : Vec G) (x : Bool × G) : ℂ :=
  Dual.read (fun a => turn (f a) v x) χ

private theorem mode_eigen {r : ℝ} {v : Vec G}
    (ev : block k *ᵥ v = r • v) (f : A → G) (χ : AddChar A ℂ) :
    block k *ᵥ mode f χ v = r • mode f χ v := by
  funext x
  have e (a : A) :
      ∑ y, block k x y * turn (f a) v y = r • turn (f a) v x := by
    have m := move (k := k) v (f a)
    rw [ev] at m
    exact congrFun m x
  simp only [mulVec,dotProduct,mode,Dual.read,mul_sum,Pi.smul_apply,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_smul_comm,← e,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem mode_zero (od : Odd (Fintype.card A))
    {χ : AddChar A ℂ} (hχ : χ ≠ 0) {f : A → G} (hom : ∀ a b, f (a+b) = f a*f b)
    (v : Vec G) (i : Bool) : ∑ g, mode f χ v (i,g)^2 = 0 := by
  have choose : ∃ d : A, χ (-d)^2 ≠ 1 := by
    by_contra! bad
    apply Dual.no_two od hχ
    apply AddChar.ext
    intro x
    simpa [sq,AddChar.add_apply] using bad (-x)
  obtain ⟨d,ne⟩ := choose
  have act (g) : mode f χ v (i,f d * g) = χ (-d)*mode f χ v (i,g) := by
    have e := Dual.shift (fun a => turn (f a) v (i,g)) χ d
    simpa only [mode,turn,hom,mul_assoc] using e
  have e := Equiv.sum_comp (Equiv.mulLeft (f d)) (fun g => mode f χ v (i,g)^2)
  simp only [Equiv.coe_mulLeft,act,mul_pow,← mul_sum] at e
  exact (mul_eq_zero.mp (by rw [sub_mul,e,one_mul,sub_self] :
    (χ (-d)^2-1) * (∑ g, mode f χ v (i,g)^2) = 0)).resolve_left (sub_ne_zero.mpr ne)

/-- Choose a nonconstant Fourier component on a cyclic subgroup.
Its square has zero sum on each block since the order is odd. -/
theorem isotropic (h : Setup k) (odd : Odd (Fintype.card G))
    {r : ℝ} (gt : 2 < r) {v : Vec G} (nz : v ≠ 0)
    (ev : block k *ᵥ v = r • v) :
    ∃ w : Vec G, w ≠ 0 ∧ block k *ᵥ w = r • w ∧ ∀ i, ∑ g, w (i,g)^2 = 0 := by
  obtain ⟨g,x,moved⟩ := distinct h gt nz ev
  have ne : g ≠ 1 := by
    rintro rfl
    simp [turn] at moved
  have big : 1 < orderOf g := by
    have := orderOf_pos g
    have := mt orderOf_eq_one_iff.mp ne
    omega
  let : NeZero (orderOf g) := ⟨by omega⟩
  let f (a : ZMod (orderOf g)) := g^a.val
  have hom (a b) : f (a+b) = f a*f b := by
    simp only [f,ZMod.val_add,pow_mod_orderOf,pow_add]
  have vary : turn (f 1) v x ≠ turn (f 0) v x := by
    have id : (1 : ZMod (orderOf g)).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt big)
    simpa [f,turn,id] using moved
  obtain ⟨χ,hχ,high⟩ := Dual.detect (fun a => turn (f a) v x) (x := 1) vary
  have od : Odd (Fintype.card (ZMod (orderOf g))) := by
    rw [ZMod.card]
    exact Odd.of_dvd_nat odd orderOf_dvd_card
  refine ⟨mode f χ v,?_,mode_eigen ev f χ,mode_zero od hχ hom v⟩
  intro zero
  exact high (congrFun zero x)

end Setup

end Full

end ConductorDescent.Interval.Peak
