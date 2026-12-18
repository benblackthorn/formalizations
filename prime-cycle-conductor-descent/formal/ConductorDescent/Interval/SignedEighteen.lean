module

public import ConductorDescent.Interval.SignedEighteenRows
import ConductorDescent.Interval.ListCycles

/-!
# The signed obstruction at order eighteen

The two five-cycles account for all the corrections at a lag with
no fifth agreement. Both give five seventh agreements. Each of the
four seven-cycles gives one more, so twelve remain after correction.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary SmallNorm Pentad Further.Range
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {a b : G → Fin 5} {c d : G → Fin 7}

private theorem counted (n : Fintype.card G = 18) (lag : ShortLags k A B) (t : G)
    (ne : t ≠ 1) : ∃ S T, rowBag (correctedList A B t) = S + T ∧
      Uniform k 5 S ∧ Uniform k 7 T ∧ S.card = 10 ∧ T.card = 28 := by
  have len : (rowBag (correctedList A B t)).card = 38 := by rw [corrected_length,n]
  obtain ⟨S,T,eq,s,u,h⟩ := (lag t ne).counts (.inr len)
  exact ⟨S,T,eq,s,u,by omega⟩

theorem fifth_rule (hk : 0 < k) (n : Fintype.card G = 18) (lag : ShortLags k A B)
    (l : Reads 7 A a) (r : Reads 7 B b) : Rule a b := by
  intro t ne i
  obtain ⟨S,T,eq,s,u,len,_⟩ := counted n lag t ne
  have pow (x) (h : x ∈ S) := l.labels r t (z := x)
    (by rw [eq]; exact Multiset.mem_add.mpr (.inl h))
  have first := spread hk s (by decide) pow (value_mem i)
  have last := collapse u (dvd_refl 7) (value i)
  have h := l.corrected r t i
  rw [eq,powerCount_add] at h
  rw [get_columnRow]
  by_cases hi : i = 0 <;> simp [hi] at first last h ⊢ <;> omega

theorem seventh_need (hk : 0 < k) (n : Fintype.card G = 18) (lag : ShortLags k A B)
    (l : Reads 7 A a) (r : Reads 7 B b) (p : Reads 5 A c) (q : Reads 5 B d)
    (t : G) (ne : t ≠ 1) (zero : (columnRow a b t).get 0 = 0) :
    12 ≤ Digits.column c t 0 + Digits.column d t 0 := by
  obtain ⟨S,T,eq,s,u,len,size⟩ := counted n lag t ne
  have pow (x) (h : x ∈ S) := l.labels r t (z := x)
    (by rw [eq]; exact Multiset.mem_add.mpr (.inl h))
  have pow' (x) (h : x ∈ T) := p.labels q t (z := x)
    (by rw [eq]; exact Multiset.mem_add.mpr (.inr h))
  have first := spread hk s (by decide) pow (one_pow _)
  have last := spread hk u (by decide) pow' (one_pow _)
  have h := l.corrected r t 0
  have j := p.corrected q t 0
  have marks := marked_corrected A B t
  rw [get_columnRow] at zero
  rw [eq,Multiset.count_add] at marks
  rw [eq,powerCount_add,value_zero,ite_eq_left rfl] at h j
  have m := marked_blocks hk s
  have v := marked_blocks hk u
  omega

/-- No signed pair in the thirty-fifth roots survives the two-coordinate test. -/
theorem exclude_eighteen (hk : 0 < k) (n : Fintype.card G = 18)
    (l : Eighteen k A) (r : Eighteen k B) (lag : ShortLags k A B)
    (left : IsRow 35 A) (right : IsRow 35 B) : False := by
  obtain ⟨a,u⟩ := read (A := A) (m := 7) (p := 5) (fun x => by rw [← pow_mul]; exact left x)
  obtain ⟨b,v⟩ := read (A := B) (m := 7) (p := 5) (fun x => by rw [← pow_mul]; exact right x)
  obtain ⟨c,w⟩ := read (A := A) (m := 5) (p := 7) (fun x => by rw [← pow_mul]; exact left x)
  obtain ⟨d,z⟩ := read (A := B) (m := 5) (p := 7) (fun x => by rw [← pow_mul]; exact right x)
  exact Pentad.exclude n (l.fifth hk u) (r.fifth hk v) (fifth_rule hk n lag u v)
    (l.seventh hk u w) (r.seventh hk v z) (seventh_need hk n lag u v w z)

end ConductorDescent.Interval.SignedEven
