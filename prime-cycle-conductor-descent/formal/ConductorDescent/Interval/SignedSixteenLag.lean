module

public import ConductorDescent.Interval.SignedBlocks
public import ConductorDescent.Interval.DyadicEnd
import ConductorDescent.Interval.ListCycles

/-!
# Projecting the six cycles at order sixteen

The four pentagons and two heptagons give congruences in either
coordinate. The seventh reading suffices for two positive rows.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm Digits Further.Range
open scoped Classical

universe u

variable {m k : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {a b : G → Fin 5} {c d : G → Fin 7}

theorem Positive.seventh (l : Positive k 5 5 A) (hk : 0 < k)
    (dm : 5 ∣ m) (g : Reads m A c) : ∃ i j r, Dyadic.Inventory c i j r := by
  obtain ⟨_,eq,_,x,hx,_,⟨_,_,y,hy,z,hz,rfl⟩,rfl⟩ := l
  have p := g.extra eq
  have five : Nat.Prime 5 := by decide
  obtain ⟨i,u⟩ := index (p x (by simp [origin hk five hx]))
  obtain ⟨j,v⟩ := index (p y (by simp [origin hk five hy]))
  obtain ⟨r,w⟩ := index (p z (by simp [origin hk five hz]))
  refine ⟨i,j,r,fun s => ?_⟩
  simp only [g.extra_count eq,powerCount_add,count_full five dm,u,v,w,value_inj.eq_iff,
    eq_comm (a := i) (b := s),eq_comm (a := j) (b := s),eq_comm (a := r) (b := s),
    add_assoc]

variable [Group G]

private theorem counted (n : Fintype.card G = 16) (lag : ShortLags k A B) (t : G)
    (ne : t ≠ 1) : ∃ S T, rowBag (correctedList A B t) = S + T ∧
      Uniform k 5 S ∧ Uniform k 7 T ∧ S.card = 20 ∧ T.card = 14 := by
  have len : (rowBag (correctedList A B t)).card = 34 := by rw [corrected_length,n]
  obtain ⟨S,T,eq,s,u,h⟩ := (lag t ne).counts (.inl len)
  exact ⟨S,T,eq,s,u,by omega⟩

theorem seventh_rule (hk : 0 < k) (n : Fintype.card G = 16) (lag : ShortLags k A B)
    (dm : 5 ∣ m) (pm : ¬ 7 ∣ m) (l : Reads m A c) (r : Reads m B d) : Dyadic.Rule c d := by
  intro t ne i nz
  obtain ⟨S,T,eq,s,u,_,len⟩ := counted n lag t ne
  have pow (x) (h : x ∈ T) := l.labels r t (z := x)
    (by rw [eq]; exact Multiset.mem_add.mpr (.inr h))
  have first := collapse s dm (value i)
  have last := spread hk u pm pow (value_mem i)
  have h := l.corrected r t i
  rw [eq,powerCount_add,ite_eq_right nz] at h
  omega

/-- Two positive rows are impossible as soon as their seventh projection is available. -/
theorem exclude_two_positive (hk : 0 < k) (n : Fintype.card G = 16)
    (l : Positive k 5 5 A) (r : Positive k 5 5 B) (lag : ShortLags k A B)
    (dm : 5 ∣ m) (pm : ¬ 7 ∣ m) (left : ∀ x, (A x ^ m) ^ 7 = 1)
    (right : ∀ x, (B x ^ m) ^ 7 = 1) : False := by
  obtain ⟨c,u⟩ := read left
  obtain ⟨d,v⟩ := read right
  obtain ⟨_,_,_,first⟩ := l.seventh hk dm u
  obtain ⟨_,_,_,last⟩ := r.seventh hk dm v
  exact Dyadic.exclude n first last (seventh_rule hk n lag dm pm u v)

/-- The fifth differences after removing the two corrections. -/
@[expose]
def FifthRule (a b : G → Fin 5) : Prop :=
  ∀ t, t ≠ 1 → ∀ i, (column a t i + column b t i) % 7 = if i = 0 then 2 else 4

theorem fifth_sixteen (hk : 0 < k) (n : Fintype.card G = 16) (lag : ShortLags k A B)
    (dm : 7 ∣ m) (pm : ¬ 5 ∣ m) (l : Reads m A a) (r : Reads m B b) : FifthRule a b := by
  intro t ne i
  obtain ⟨S,T,eq,s,u,len,_⟩ := counted n lag t ne
  have pow (x) (h : x ∈ S) := l.labels r t (z := x)
    (by rw [eq]; exact Multiset.mem_add.mpr (.inl h))
  have first := spread hk s pm pow (value_mem i)
  have last := collapse u dm (value i)
  have h := l.corrected r t i
  rw [eq,powerCount_add] at h
  by_cases hi : i = 0 <;> simp [hi] at first last h ⊢ <;> omega

end ConductorDescent.Interval.SignedEven
