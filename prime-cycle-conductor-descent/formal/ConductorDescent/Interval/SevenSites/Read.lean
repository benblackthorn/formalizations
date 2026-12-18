module

public import ConductorDescent.Interval.SevenSites.Lifts
public import ConductorDescent.Interval.SevenSites.Labels
import ConductorDescent.Interval.SevenSites.Site

/-!
# Reading the sign balance and the number of moving slots
-/

public section

namespace ConductorDescent.Interval.SevenSites

open BinaryHeights

universe u

variable {G : Type u} {W : G → ℂ} {u : G → ℤ} {a : Line.Triple} {s : Signs}

/-- Each slot of the completed row contributes one copy of either sign. -/
private theorem per_slot (e : Site ≃ G) (hw : ∀ i, sign (s i) = W (e i))
    (h : CycleHeights 2 W u a) {R : Type} [AddCommMonoid R] (F : Bool → ℤ → R) :
    F false 0 + seven (fun i => F (s i) (u (e i))) =
      ∑ j : Option (Fin 3), (F true (j.elim 0 a) + F false (j.elim 0 a)) := by
  obtain ⟨p,_,hp⟩ := h
  let r : (Option (Fin 3) × Bool) ≃ Option Site :=
    (((Equiv.refl _).prodCongr letters).trans p).trans (Equiv.optionCongr e.symm)
  let actual (i : Option Site) := F (i.elim false s) (i.elim 0 (u ∘ e))
  have term (j : Option (Fin 3)) (z : Bool) : actual (r (j,z)) = F z (j.elim 0 a) := by
    have point := hp j (letters z)
    change completedRow W (p (j,letters z)) = sign z ∧ _ at point
    change actual ((Equiv.optionCongr e.symm) (p (j,letters z))) = _
    cases eq : p (j,letters z) with
    | none =>
      rw [eq] at point
      have v : false = z := separate point.1
      exact congrArg₂ F v point.2
    | some x =>
      rw [eq] at point
      have v : s (e.symm x) = z :=
        separate ((hw _).trans (by rw [e.apply_symm_apply]; exact point.1))
      change F (s (e.symm x)) (u (e (e.symm x))) = _
      rw [e.apply_symm_apply]
      exact congrArg₂ F v point.2
  rw [seven_eq, show F false 0 + ∑ i, F (s i) (u (e i)) = ∑ i, actual i by
    rw [Fintype.sum_option]; rfl, ← r.sum_comp actual, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, term]

theorem stock_zero (e : Site ≃ G) (hw : ∀ i, sign (s i) = W (e i))
    (h : CycleHeights 2 W u a) (f : ℤ → Digit) (hz : f 0 = 0) :
    stock s (fun i => f (u (e i))) = 0 := by
  have eq := per_slot e hw h (fun z x => weight z * 8 ^ (f x).val)
  simpa [stock,weight,hz,show (0:Digit).val = 0 from rfl] using! eq

theorem mass_eq (e : Site ≃ G) (hw : ∀ i, sign (s i) = W (e i))
    (h : CycleHeights 2 W u a) (f : ℤ → Digit) (hz : f 0 = 0) :
    mass (fun i => f (u (e i))) = count a f + count a f := by
  have eq := per_slot e hw h (fun _ x => if f x = 0 then (0:ℕ) else 1)
  rw [Fintype.sum_option] at eq
  simpa [hz,mass,count,Finset.sum_add_distrib] using! eq

theorem level_of_flat (e : Site ≃ G) (h : CycleHeights 2 W u a) (f : ℤ → Digit)
    {r} (hf : Flat (fun i => f (u (e i))) r) : Level a f r := by
  intro i
  obtain ⟨x,hx⟩ := at_slot h i
  simpa only [e.apply_symm_apply,hx] using hf (e.symm x)

end ConductorDescent.Interval.SevenSites
