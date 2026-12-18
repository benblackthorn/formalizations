module

public import ConductorDescent.Interval.FifthIncidence

/-!
# Multiplicity requirements at the seventh and higher coordinates

Each nonidentity seventh root is needed thirty times over all
shifts. Above the first layer, each nonidentity count at any
one lag is divisible by five.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z : ℂ}

theorem Based.swap (h : Based k A B) : Based k B A := by
  intro t ne
  obtain ⟨z,w,S,left,right,s,e,v,d⟩ := h t ne
  exact ⟨z,w,S,left.swap,right.swap,s,(corrected_swap A B t).trans e,v,d⟩

theorem Based.multiple (h : Based k A B) (dm : 35 ∣ m) (nz : z ≠ 1) (nt : t ≠ 1) :
    5 ∣ powerCount m z (products t A) + powerCount m z (products t B) := by
  obtain ⟨a,b,S,left,right,s,e,v,d⟩ := h t nt
  have f := Time.corrected_power m z A B t
  rw [e,powerCount_add,powerCount_add,ite_eq_right (Ne.symm nz),zero_add] at f
  have pm := dvd_trans (by decide : 7 ∣ 35) dm
  have zero (x : ℂ) (hx : x ^ 35 = 1) : powerCount m z (cycleBag 7 x) = 0 := by
    rw [count_full (by decide) pm]
    obtain ⟨r,rfl⟩ := dm
    rw [pow_mul,hx,one_pow,ite_eq_right (Ne.symm nz)]
  rw [← f,zero _ v,zero _ d,zero_add,zero_add]
  exact collapse s (dvd_trans (by decide : 5 ∣ 35) dm) z

theorem Based.fifth (h : Based k A B) (hk : 0 < k) (hz : z ∈ axis 7) (nt : t ≠ 1) :
    2 ≤ powerCount 5 z (products t A) + powerCount 5 z (products t B) := by
  obtain ⟨a,b,S,left,right,_,e,v,d⟩ := h t nt
  obtain ⟨nz,eq⟩ := (axis_mem (by decide : Nat.Prime 7)).mp hz
  have f := Time.corrected_power 5 z A B t
  rw [e,powerCount_add,powerCount_add,ite_eq_right (Ne.symm nz),zero_add] at f
  have pm : ¬ 7 ∣ 5 := by decide
  rw [through hk left.prime pm left.letter (by rw [← pow_mul]; exact v) eq,
    through hk right.prime pm right.letter (by rw [← pow_mul]; exact d) eq] at f
  omega

theorem total_lower (hk : 0 < k) (l : L.Pentagons) (u : R.Pentagons)
    (n : Fintype.card G = 16) (dm : 5 ∣ m) (ne : z ≠ 1) (b : ℕ)
    (low : ∀ t, t ≠ 1 → b ≤ powerCount m z (products t A) + powerCount m z (products t B)) :
    15*b ≤ L.tally m z + R.tally m z := by
  have part := sum_le_sum (s := univ.erase (1 : G)) (fun t ht => low t (mem_erase.mp ht).1)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,n,smul_eq_mul] at part
  rw [← Layout.all_pairs hk l dm ne,← Layout.all_pairs hk u dm ne,← sum_add_distrib]
  exact part.trans (sum_le_sum_of_subset (erase_subset _ _))

theorem Based.quota (h : Based k A B) (hk : 0 < k) (l : L.Pentagons) (u : R.Pentagons)
    (n : Fintype.card G = 16) (hz : z ∈ axis 7) :
    30 ≤ L.tally 5 z + R.tally 5 z :=
  total_lower hk l u n (dvd_refl 5) ((axis_mem (by decide)).mp hz).1 2
    (fun _ ne => h.fifth hk hz ne)

end ConductorDescent.Interval.SignedEven
