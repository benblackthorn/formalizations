module

public import BHFifthStatement
public import BHP12ModelChange

import BHFifthWalk
import BHFifthTrace
import BHFifthCyclic

/-! Transport the two orbit counts through a common relabelling, and
evaluate the all-Fourier representative directly on the four sections. -/

public section

namespace Butson.Fifth.Orbit

open DirectionLaw DirectionLaw.Optimizer
open DirectionLaw.Exceptional.PowerTrace
open BHT11FifthGap (Base)
local notation "Z" => ZMod 5

noncomputable section

private theorem equiv_hits (a : Equiv.Perm Address) (f : Address → Address) :
    hits (fun z : Address => a (f (a.symm z))) = hits f := by
  have count (g : Address → Address) :
      hits g = (∑ x : Address, if g x = x then 1 else 0 : ℕ) := by
    simp only [Finset.sum_boole, Nat.cast_id]
    rfl
  rw [count, count, ← Equiv.sum_comp a]
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

private theorem same_mass {I : Type} (f g : I → Address → Address)
    (a : Equiv.Perm Address) (e : ∀ i z, a (f i z) = g i (a z)) :
    mass (Set.range f) 1 = mass (Set.range g) 1 := by
  let move (p : ↥(Set.range f)) : ↥(Set.range g) :=
    ⟨fun z => a (p.val (a.symm z)),by
      obtain ⟨i,hi⟩ := p.property
      exact ⟨i,funext fun z => by rw [← hi, e, Equiv.apply_symm_apply]⟩⟩
  have eq (i : I) : move ⟨f i,i,rfl⟩ = ⟨g i,i,rfl⟩ := by
    apply Subtype.ext
    exact funext fun z => (e i (a.symm z)).trans (congrArg (g i) (a.apply_symm_apply z))
  have bij : Function.Bijective move := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext z
      have ha := congrFun (congrArg Subtype.val he) (a z)
      change a (x.val (a.symm (a z))) = a (y.val (a.symm (a z))) at ha
      simpa only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] using ha
    · rintro ⟨_,i,rfl⟩
      exact ⟨_,eq i⟩
  let _ := Fintype.ofFinite ↥(Set.range f)
  refine (through (Equiv.refl ↥(Set.range f)) 1).trans (Eq.trans ?_
    (through (Equiv.ofBijective move bij) 1).symm)
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun n : ℕ => (n : ℝ)^1)
    (equiv_hits a x.val).symm)

/-- Physical seed defects are unchanged by the decoder's relabellings. -/
theorem preserved {π τ : Family 5} (h : Related π τ) :
    Quintic.R τ 1 = Quintic.R π 1 ∧ Quintic.S τ 1 = Quintic.S π 1 := by
  obtain ⟨a,ha⟩ := conjugate h
  have hp (n : ℕ) (z : Address) : a ((turn τ)^[n] z) = (turn π)^[n] (a z) := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      exact congrArg ((turn π)^[n]) (ha 1 z)
  have hw (ws) (z : Address) : a (word τ ws z) = word π ws (a z) := by
    induction ws with
    | nil => rfl
    | cons w ws ih => simp only [word, ha, ih]
  rw [(traces τ _).1, (traces π _).1, (traces τ _).2, (traces π _).2,
    (same_sizes h).1, (same_sizes h).2]
  exact ⟨congrArg (fun r : ℝ => r / cyclic π)
    (same_mass (fun n : ℕ => (turn τ)^[n]) (fun n => (turn π)^[n]) a hp),
    congrArg (fun r : ℝ => r / joint π) (same_mass (word τ) (word π) a hw)⟩

private theorem fifth (x : Address) : Function.IsPeriodicPt (turn plain) 5 x := by
  obtain ⟨t,l,h,d⟩ := x
  change turn plain (turn plain (turn plain (turn plain (turn plain (t,l,h,d))))) = (t,l,h,d)
  have z : ∀ a b : Z, a-b-b-b-b-b = a := by decide
  simp only [turn_rule, plain, Equiv.refl_symm, Equiv.refl_apply, sub_sub_cancel]
  rw [z,z]

private def trivialSection (h : NZ) : Section (powers plain) h.val Base where
  point := id
  cover x := ⟨x, (cycle plain).refl _⟩
  apart := by
    rintro x y ⟨_,⟨n,rfl⟩,eq⟩
    change (turn plain)^[n] (atZero h.val x) = atZero h.val y at eq
    have k := return_time h.property eq
    rw [← (fifth _).iterate_mod_apply n, Nat.mod_eq_zero_of_dvd k] at eq
    exact congrArg (fun z : Address => (z.1,z.2.2.2)) eq

private theorem plain_order : cyclic plain = 5 := by
  let f := fun i : Fin 5 => (⟨(turn plain)^[i.val],i.val,rfl⟩ : ↥(powers plain))
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      let x : Address := (0,0,1,0)
      have he := congrFun (congrArg Subtype.val e) x
      change (turn plain)^[i.val] x = (turn plain)^[j.val] x at he
      have g := (clock plain i.val x).1
      rw [he, (clock _ _ _).1] at g
      change (0 : Z) - (j.val : Z) * 1 = 0 - (i.val : Z) * 1 at g
      simp only [mul_one, sub_right_inj] at g
      exact (by decide : ∀ i j : Fin 5, (j.val : Z) = (i.val : Z) → i = j) i j g
    · rintro ⟨_,n,rfl⟩
      exact ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩,
        Subtype.ext (funext fun x => (fifth x).iterate_mod_apply n)⟩
  rw [cyclic, ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

/-- The constant profile has cyclic order five and 145 orbits in both fields. -/
theorem fourier : cyclic plain = 5 ∧ Quintic.R plain 1 = 145 ∧ Quintic.S plain 1 = 145 := by
  have eq : powers plain = image plain := by
    ext f
    let inc := fun g : ↥(powers plain) => (⟨g.val, included plain g.property⟩ : ↥(image plain))
    have inj : Function.Injective inc := by
      intro a b e
      exact Subtype.ext (congrArg (fun x : ↥(image plain) => x.val) e)
    have bij := (Nat.bijective_iff_injective_and_card inc).2 ⟨inj,fourier_zero⟩
    refine ⟨fun h => included plain h, fun h => ?_⟩
    obtain ⟨g,hg⟩ := bij.2 ⟨f,h⟩
    exact (show g.val = f from congrArg Subtype.val hg) ▸ g.property
  have e := count_sections (I := fun _ => Base) plain (cycle plain)
    (Set.Subset.refl _) (included plain) trivialSection
  have n : Fintype.card NZ = 4 := by decide
  have m : Fintype.card Base = 25 := by decide
  have d : Quintic.R plain 1 = 145 := by
    rw [(traces _ _).1, cyclic, e]
    simp only [m, Finset.sum_const, Finset.card_univ, n, nsmul_eq_mul]
    norm_num
  refine ⟨plain_order,d,?_⟩
  rw [(traces _ _).2, ← fourier_zero, ← eq, ← (traces _ _).1, d]

end

end Butson.Fifth.Orbit
