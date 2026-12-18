module

public import ConductorDescent.Interval.NineteenHeptagons
public import ConductorDescent.Interval.NineteenTallies
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.VanishingDigits

/-!
# Converting seventh-power histograms to digit differences

Use the same primitive root in the two rows. Corrections have
digit zero both in a completed row and in a lag list.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B} {J : Layout k A B}

variable {e f : G → Fin 5} {ζ : ℂ}

private theorem eq_digit (prim : IsPrimitiveRoot ζ 5) (i j : Fin 5) :
    ζ ^ i.val = ζ ^ j.val ↔ i = j :=
  ⟨fun eq => Fin.ext (prim.pow_inj i.isLt j.isLt eq), fun h => by rw [h]⟩

private theorem zero_digit (prim : IsPrimitiveRoot ζ 5) (j : Fin 5) :
    1 = ζ ^ j.val ↔ j = 0 := by
  rw [eq_comm]
  simpa only [Fin.val_zero,pow_zero] using eq_digit prim j 0

private theorem alphabet (prim : IsPrimitiveRoot ζ 5) (i : Fin 5) :
    (ζ ^ i.val) ^ 5 = 1 := by
  rw [pow_right_comm,prim.pow_eq_one,one_pow]

omit [Group G] in
theorem completed_digit (prim : IsPrimitiveRoot ζ 5)
    (enc : ∀ x, A x ^ 7 = ζ ^ (e x).val) (d : Fin 5) :
    powerCount 7 (ζ ^ d.val) (rowBag (completedRow A)) =
      digitCount e d + (if d = 0 then 1 else 0) := by
  rw [powerCount_row,Fintype.sum_option,value_count,add_comm]
  simp only [completedRow,Option.elim_none,Option.elim_some,one_pow,
    zero_digit prim,enc,eq_digit prim]

omit [Fintype G] in
private theorem at_shift (prim : IsPrimitiveRoot ζ 5)
    (enc : ∀ x, A x ^ 7 = ζ ^ (e x).val) (x t : G) :
    (A x * star (A (x * t))) ^ 7 = ζ ^ (differenceWord e t x).val := by
  rw [mul_pow, ← star_pow,enc,enc,differenceWord,Fin.val_sub,
    ← pow_eq_pow_mod _ prim.pow_eq_one,
    show 5 - (e (x * t)).val + (e x).val = (e x).val + 5 - (e (x * t)).val by omega,
    power_difference prim]

theorem corrected_digit (prim : IsPrimitiveRoot ζ 5)
    (a : ∀ x, A x ^ 7 = ζ ^ (e x).val) (b : ∀ x, B x ^ 7 = ζ ^ (f x).val)
    (t : G) (d : Fin 5) :
    powerCount 7 (ζ ^ d.val) (rowBag (correctedList A B t)) =
      tally e f t d + (if d = 0 then 2 else 0) := by
  rw [powerCount_row,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option,
    tally,value_count,value_count]
  simp only [correctedList,completedRow,Sum.elim_inl,Sum.elim_inr,Option.elim_none,
    Option.elim_some,one_pow,zero_digit prim,at_shift prim a,at_shift prim b,eq_digit prim]
  split <;> omega

theorem Layout.histograms (J : Layout k A B) (mixed : MixedLag k A B) :
    ∃ e f : G → Fin 5, Histograms e f := by
  obtain ⟨a,b⟩ := J.confines mixed
  have prim := root_primitive 5 (by decide)
  have row {W : G → ℂ} (h : IsRow 35 W) : IsRow 5 (fun x => W x ^ 7) := by
    intro x
    change (W x ^ 7) ^ 5 = 1
    rw [← pow_mul]
    exact h x
  obtain ⟨e,he⟩ := row_exponents prim (row a)
  obtain ⟨f,hf⟩ := row_exponents prim (row b)
  refine ⟨e,f,J.pair.size,?_,?_,?_,?_⟩
  · intro d
    rw [← completed_digit prim he]
    exact J.fst.power_counts J.pair.odd.pos J.pair.size a (alphabet prim d)
  · intro d
    rw [← completed_digit prim hf]
    exact J.snd.power_counts J.pair.odd.pos J.pair.size b (alphabet prim d)
  · intro t ne
    have eq := corrected_digit prim he hf t 0
    rw [Fin.val_zero,pow_zero,ite_eq_left rfl,(J.power_counts mixed ne).1] at eq
    omega
  intro t ne d dn
  have := (J.power_counts mixed ne).2 _ (alphabet prim d)
  rwa [corrected_digit prim he hf,ite_eq_right dn,add_zero] at this

end ConductorDescent.Interval.Nineteen
