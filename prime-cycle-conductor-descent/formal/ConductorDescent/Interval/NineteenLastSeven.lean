module

public import ConductorDescent.Interval.NineteenOutside
import ConductorDescent.SmallNorm.LagProduct
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The product of the one remaining seven-cycle

Three eleven-cycles collapse to the identity. The total product
is one, so the projected seventh powers of the remaining seven
labels are one as well. Exactly six entries can differ from one.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

theorem remove_length (pack : Packing k X L) (mem : s ∈ L) :
    ∃ z ∈ roots k, ∃ Y, Packing k Y (L.erase s) ∧ X = cycleBag s z + Y := by
  induction pack with
  | nil => simp at mem
  | @cons p a X L pp pd ha tail ih =>
    by_cases eq : p = s
    · subst p
      exact ⟨a,ha,X,by rw [List.erase_cons_head]; exact tail,rfl⟩
    obtain ⟨z,hz,Y,rem,form⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
    rw [List.erase_cons_tail (by simpa using eq)]
    exact ⟨z,hz,_,.cons pp pd ha rem,by rw [form,add_left_comm]⟩

theorem remaining_units (pack : Packing k X L) (only : ∀ p ∈ L, p = s) (dv : s ∣ m)
    (base : ∀ z ∈ roots k, cycleBag s z ≤ X → z ^ m = 1) :
    X.prod ^ m = 1 ∧ powerCount m 1 X = X.card := by
  have all (u) (mem : u ∈ X) : u ^ m = 1 := by
    induction pack with
    | nil => simp at mem
    | @cons p a X L pp pd ha tail ih =>
      obtain rfl := only p (by simp)
      rcases Multiset.mem_add.mp mem with u | v
      · exact (powered dv (cycle_power pp u)).trans (base _ ha le_self_add)
      exact ih (fun r h => only r (List.mem_cons_of_mem _ h))
        (fun z hz sub => base z hz (sub.trans le_add_self)) v
  constructor
  · clear base only pack
    induction X using Multiset.induction_on with
    | empty => simp
    | cons a X ih =>
      rw [Multiset.prod_cons, mul_pow, all a (Multiset.mem_cons_self _ _),
        ih (fun z h => all z (Multiset.mem_cons_of_mem h)), one_mul]
  rw [← Multiset.card_map (· ^ m), powerCount]
  apply Multiset.count_eq_card.mpr
  intro a ha
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp ha
  exact (all _ hu).symm

theorem last_seven (h : Pair k A B) (pack : Packing k (rowBag (correctedList A B t)) L)
    (len : L.length = 4) (num : L.count 7 = 1) (many : L.count 11 = 3)
    (base : ∀ z ∈ roots k, cycleBag 11 z ≤ rowBag (correctedList A B t) → z ^ 55 = 1) :
    powerCount 55 1 (rowBag (correctedList A B t)) = 34 := by
  obtain ⟨z,hz,Y,tail,eq⟩ := remove_length pack
    (List.count_pos_iff.mp (by omega : 0 < L.count 7))
  have only (p) (hp : p ∈ L.erase 7) : p = 11 := by
    have mem : 7 ∈ L := List.count_pos_iff.mp (by omega)
    have full : (L.erase 7).count 11 = (L.erase 7).length := by
      rw [List.length_erase_of_mem mem, List.count_erase_of_ne (by decide : 11 ≠ 7)]
      omega
    exact (List.count_eq_length.mp full _ hp).symm
  rw [eq] at base
  obtain ⟨prod,cnt⟩ := remaining_units tail only (by decide : 11 ∣ 55)
    (fun x hx sub => base x hx (sub.trans le_add_self))
  have tel := lag_product h.odd.pos h.row h.swap.row t
  have card := corrected_length A B t
  rw [eq, Multiset.prod_add, odd_cycle_product (by decide)] at tel
  rw [eq, Multiset.card_add, card_cycleBag, h.size] at card
  have val := congrArg (fun x : ℂ => x ^ 55) tel
  rw [mul_pow,prod,mul_one,pow_right_comm,one_pow] at val
  rw [eq,powerCount_add,cnt,count_coprime h.odd.pos hz (by decide) (by decide),one_pow,val]
  simp only [ite_true]
  omega

end ConductorDescent.Interval.Nineteen
