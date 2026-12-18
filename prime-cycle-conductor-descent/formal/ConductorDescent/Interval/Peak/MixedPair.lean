module

public import ConductorDescent.Interval.Peak.OddPair

/-!
# Divisible mixed counts force the two odd sites into different parts
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {O M T : Finset G} {t : G}

theorem two_sites (a : Marked p G H O M) (g : ClosedGroup H) (three : H.card=3)
    (sp : Sparse H (free O M)) (sub : T ⊆ O) (size : T.card = p)
    (ht : t ∈ H) (ne : t ≠ 1) :
    cuts T (O \ T) t + cuts (O \ T) T t + 2*cuts T T t = p := by
  have total : (∑ u ∈ H, cuts T O u) = T.card*2 := by
    have w := coset_sum T O H 1
    simp only [one_mul,mul_one] at w
    rw [w]
    exact (sum_congr rfl (s₂ := T) (g := fun _ => 2)
      (fun _ hx => a.visits g three sp (sub hx))).trans (by rw [sum_const,smul_eq_mul])
  have atOne : cuts T O 1 = T.card := by
    rw [cuts,filter_true_of_mem (fun _ h => by rw [mul_one];exact sub h)]
  obtain ⟨eq,l,r⟩ := three_terms a g three ht ne
  have swap : cuts T (O \ T) t⁻¹ = cuts (O \ T) T t := cuts_inv _ _ _
  rw [eq,sum_insert l,sum_insert r,sum_singleton,atOne,
    split_odd sub t,split_odd sub t⁻¹,cuts_inv T T,swap] at total
  omega

theorem no_equal {x y i j : ℕ} (pp : p.Prime) (lo : 11 ≤ p)
    (l : x + 2*i = p) (r : y + 2*j = p) (d : p ∣ x+y) : i=0 ∧ j=0 := by
  have v : 2*p = x+y + 2*(i+j) := by omega
  have h : p ∣ 2*(i+j) := by
    have q := Nat.dvd_sub (dvd_mul_left p 2) d
    rwa [v,Nat.add_sub_cancel_left] at q
  have di := (pp.dvd_mul.mp h).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
  by_contra bad
  have := Nat.le_of_dvd (show 0 < i+j by omega) di
  omega

theorem thin_odd {V N W : Finset G} (pp : p.Prime) (lo : 11 ≤ p)
    (g : ClosedGroup H) (three : H.card=3)
    (a : Marked p G H O M) (b : Marked p G H V N)
    (sp : Sparse H (free O M)) (sq : Sparse H (free V N))
    (sub : T ⊆ O) (sub' : W ⊆ V) (size : T.card=p) (size' : W.card=p)
    (div : ∀ t ∈ H, p ∣ cuts T (O \ T) t + cuts (O \ T) T t +
      (cuts W (V \ W) t + cuts (V \ W) W t)) :
    Sparse H T ∧ Sparse H W := by
  have z (t : G) (ht : t ∈ H) (ne : t ≠ 1) :=
    no_equal pp lo (two_sites a g three sp sub size ht ne)
      (two_sites b g three sq sub' size' ht ne) (div t ht)
  exact ⟨fun _ ht h => (z _ ht h).1,fun _ ht h => (z _ ht h).2⟩

end Rectangle

end ConductorDescent.Interval.Peak
