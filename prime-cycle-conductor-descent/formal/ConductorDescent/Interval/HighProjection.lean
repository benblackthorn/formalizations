module

public import ConductorDescent.Interval.HighEnd
public import ConductorDescent.Interval.FifthAnchor
import ConductorDescent.Interval.Small.MovingPower

/-!
# Choosing the least projecting power at sixteen

One row already lies in the thirty-fifth roots. Isolate the
desired prime on the other row by the least positive multiple
of the complementary prime. A further factor of the desired
prime would give the impossible one-row congruences.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k p q m : ℕ} [NeZero p] {G : Type u} [Fintype G] [Group G]
  {A B : G → ℂ} {a : G → Fin p}

omit [Group G] in
theorem Positive.higher (l : Positive k 5 5 A) (hk : 0 < k)
    (dm : 5 ∣ m) (g : Reads m A a) : ∃ i j r, High.Inventory a i j r := by
  obtain ⟨_,eq,_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,rfl⟩ := l
  have v := g.extra eq
  have five : Nat.Prime 5 := by decide
  obtain ⟨i,u⟩ := index (v x (by simp [origin hk five hx]))
  obtain ⟨j,t⟩ := index (v y (by simp [origin hk five hy]))
  obtain ⟨r,w⟩ := index (v z (by simp [origin hk five hz]))
  refine ⟨i,j,r,fun s => ?_⟩
  simp only [g.extra_count eq,powerCount_add,count_full five dm,u,t,w,value_inj.eq_iff,
    eq_comm (a := i) (b := s),eq_comm (a := j) (b := s),eq_comm (a := r) (b := s),
    add_assoc]

theorem Based.rule (h : Based k A B) (left : IsRow 35 A)
    (dm : 35 ∣ m) (g : Reads m B a) : High.Rule a := by
  intro t nt d nz
  have v : value d ≠ 1 := fun eq => nz ((value_one d).mp eq.symm)
  have fixed (x : G) : A x ^ m = 1 := by
    obtain ⟨r,rfl⟩ := dm
    rw [pow_mul,show A x ^ 35 = 1 from left x,one_pow]
  have one : powerCount m (value d) (products t A) = 0 := by
    simp only [products,powerCount_row,mul_pow,← star_pow,fixed,star_one,one_mul,
      ite_eq_right (Ne.symm v),sum_const_zero]
  have e := h.multiple dm v nt
  rw [one,zero_add,g.products] at e
  exact e

theorem Based.project (h : Based k A B) (hk : 0 < k) (n : Fintype.card G = 16)
    (left : IsRow 35 A) (right : IsRow k B) (pos : Positive k 5 5 B)
    (which : p = 5 ∨ p = 7) (qp : q*p = 35) :
    ∃ m, q ∣ m ∧ ¬ p ∣ m ∧ (∀ x, (A x ^ m) ^ p = 1) ∧ ∀ x, (B x ^ m) ^ p = 1 := by
  have prime : p.Prime := by rcases which with rfl | rfl <;> decide
  have qpos : 0 < q := by rcases which with rfl | rfl <;> omega
  have cop : q.Coprime p := by
    rcases which with rfl | rfl
    · rw [show q = 7 by omega]; decide
    rw [show q = 5 by omega]; decide
  obtain ⟨m,dm,b,least⟩ := Small.SingleShift.pick hk right prime qpos cop
  have no : ¬ p ∣ m := by
    intro pm
    have dv : 35 ∣ m := qp ▸ cop.mul_dvd_of_dvd_of_dvd dm pm
    obtain ⟨a,g⟩ := read b
    obtain ⟨_,_,_,inv⟩ := pos.higher hk (dvd_trans (by decide : 5 ∣ 35) dv) g
    have few := least pm
    rw [← value_zero (p := p),g.count] at few
    exact High.exclude which n inv (h.rule left dv g) few
  refine ⟨m,dm,no,fun x => ?_,b⟩
  obtain ⟨r,rfl⟩ := dm
  rw [← pow_mul,mul_right_comm,qp,pow_mul,show A x ^ 35 = 1 from left x,one_pow]

end ConductorDescent.Interval.SignedEven
