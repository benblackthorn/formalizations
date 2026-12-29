module

public import BHP9FreshCodec

public section

/- Four explicit evaluations. No assumed field automorphism. -/
namespace BHP9.Fresh.Scan
open scoped ComplexConjugate

/-- Index set for the four embeddings of the twelfth-root field. -/
abbrev K := Fin 4

/-- Unit exponent specifying a primitive-root substitution. -/
@[expose] def power (k : K) : ℕ :=
  match k.val with
  | 0 => 1
  | 1 => 5
  | 2 => 7
  | _ => 11

/-- Primitive twelfth root corresponding to the chosen embedding. -/
@[expose] noncomputable def root (k : K) := z ^ power k

/-- Evaluate the coefficient vector at the chosen conjugate of the root. -/
noncomputable def read (k : K) (x : Co) : ℂ :=
  (x.a : ℂ) + x.b*root k + x.c*(root k)^2 + x.d*(root k)^3

/-- Express the substituted polynomial in the original twelfth-root power basis. -/
@[expose] def substAt (k : K) (x : Co) : Co :=
  Co.plus (Co.int x.a) (Co.plus (Co.times x.b (Co.atom (power k)))
    (Co.plus (Co.times x.c (Co.atom (power k*2))) (Co.times x.d (Co.atom (power k*3)))))

theorem ev_subst (k : K) (x : Co) : Co.ev (substAt k x) = read k x := by
  simp only [substAt, Co.ev_plus, Co.ev_int, Co.ev_times, Co.ev_atom, read, root,
    pow_mul]
  ring

private theorem root_four (k : K) : root k ^ 4 = root k ^ 2 - 1 := by
  have h : Co.atom (power k*4) =
      Co.plus (Co.atom (power k*2)) (Co.int (-1)) := by fin_cases k <;> decide
  simpa [Co.ev_atom, Co.ev_plus, Co.ev_int, root, pow_mul, sub_eq_add_neg] using
    congrArg Co.ev h

private theorem root_conj (k : K) :
    conj (root k) = root k-(root k)^3 ∧
    conj (root k^2) = 1-root k^2 ∧ conj (root k^3) = -(root k^3) := by
  have h : Co.adj (Co.atom (power k)) =
      Co.plus (Co.atom (power k)) (Co.times (-1) (Co.atom (power k*3))) ∧
      Co.adj (Co.atom (power k*2)) =
        Co.plus (Co.int 1) (Co.times (-1) (Co.atom (power k*2))) ∧
      Co.adj (Co.atom (power k*3)) = Co.times (-1) (Co.atom (power k*3)) := by
    fin_cases k <;> decide
  have r := congrArg Co.ev h.1
  have s := congrArg Co.ev h.2.1
  have t := congrArg Co.ev h.2.2
  simpa [Co.ev_adj, Co.ev_plus, Co.ev_int, Co.ev_times, Co.ev_atom, root, pow_mul,
    sub_eq_add_neg] using And.intro r (And.intro s t)

theorem read_int (k : K) (n : ℤ) : read k (Co.int n) = n := by
  simp [read, Co.int]

theorem read_plus (k : K) (x y : Co) :
    read k (Co.plus x y) = read k x + read k y := by
  simp only [read, Co.plus, Int.cast_add]
  ring

theorem read_times (k : K) (n : ℤ) (x : Co) :
    read k (Co.times n x) = n * read k x := by
  simp only [read, Co.times, Int.cast_mul]
  ring

private theorem read_rot (k : K) (x : Co) : read k (Co.rot x) = read k x * root k := by
  simp only [read, Co.rot, Int.cast_neg, Int.cast_add]
  calc
    _ = (x.a : ℂ)*root k + x.b*(root k)^2 + x.c*(root k)^3 +
        x.d*((root k)^2-1) := by ring
    _ = _ := by rw [← root_four]; ring

theorem read_mul (k : K) (x y : Co) :
    read k (Co.mul x y) = read k x * read k y := by
  simp only [Co.mul, read_plus, read_times, read_rot]
  unfold read
  ring

theorem read_adj (k : K) (x : Co) : read k (Co.adj x) = conj (read k x) := by
  obtain ⟨h,u,v⟩ := root_conj k
  simp only [read, Co.adj, map_add, map_mul, map_intCast, h, u, v, Int.cast_neg,
    Int.cast_add, Int.cast_sub]
  ring

theorem read_atom (k : K) (n : ℕ) : read k (Co.atom n) = root k ^ n := by
  induction n with
  | zero =>
    change read k (Co.int 1) = (root k)^0
    simp [read_int]
  | succ n ih =>
    have h : Co.atom (n+1) = Co.rot (Co.atom n) := by
      have r : ∀ i : Fin 12, Co.atom (i.val+1) = Co.rot (Co.atom i.val) := by decide
      have e := r ⟨n%12, Nat.mod_lt n (by decide)⟩
      change Co.atom (n%12+1) = Co.rot (Co.atom (n%12)) at e
      unfold Co.atom at e ⊢
      simpa only [Nat.mod_add_mod, Nat.mod_mod] using e
    rw [h, read_rot, ih, pow_succ]

theorem read_six (k : K) (f : Site → Co) :
    read k (Co.addSix f) = ∑ i, read k (f i) := by
  simp only [Co.addSix, read_plus]
  simp [Site, Fin.sum_univ_succ]

end BHP9.Fresh.Scan
