module

public import Cyc22EraseLiveThreeCrossing

public section

/- Two shared columns cannot satisfy the binary incidence and the actual
   eighth moment together. Normalize by b−a only after proving a≠b. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical
open First (flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem conflict {x y z : Axis} (nz : z ≠ 0)
    (p : x*y + z^2 = 0) (e : -3*(x^2+y^2+2*z^2)+4*x*y=0) : False := by
  have no : ∀ i j : Axis, i*j+1 = 0 → -3*(i^2+j^2+2)+4*i*j ≠ 0 := by decide
  let i := x/z
  let j := y/z
  have a : i*z=x := div_mul_cancel₀ _ nz
  have b : j*z=y := div_mul_cancel₀ _ nz
  have n : z^2 ≠ 0 := pow_ne_zero _ nz
  have c : i*j+1 = 0 := by
    apply mul_right_cancel₀ n
    calc
      _ = (i*z)*(j*z)+z^2 := by ring
      _ = _ := by rw [a,b,p,zero_mul]
  apply no i j c
  apply mul_right_cancel₀ n
  calc
    _ = -3*((i*z)^2+(j*z)^2+2*z^2)+4*(i*z)*(j*z) := by ring
    _ = _ := by rw [a,b,e,zero_mul]

theorem no_common_pair {a b c d : Axis} {r : Dyad} {M : Finset Axis}
    (h : flat (stroke P r (a,b,c) (a,b,d) M))
    (st : Separate (a,b,c)) (ss : Separate (a,b,d)) (cd : c ≠ d)
    (nr : r.1 ≠ r.2) (pq : Disjoint (Triple.pair P) (Triple.pair r))
    (pm : Disjoint (Triple.pair P) M) (rm : Disjoint (Triple.pair r) M)
    (size : M.card = 2 ∨ M.card = 3) : False := by
  have hit := necessary_cross h st ss cd nr pq
  have ne : Moment.mass (a,b,c) ≠ Moment.mass (a,b,d) :=
    fun e => cd (add_left_cancel (show (a+b)+c=(a+b)+d from e))
  have u := Moment.forced h (show P.1 ≠ P.2 by decide) nr st ss pm rm size ne
  apply conflict (x := 2*c-a-b) (y := 2*d-a-b) (z := b-a)
    (sub_ne_zero.mpr (Ne.symm st.1))
  · calc
      _ = 2*((c-a)*(d-a)+(c-b)*(d-b)) := by ring
      _ = 0 := by rw [hit,mul_zero]
  · calc
      _ = 4*Moment.principal (a,b,c) (a,b,d) := by
        simp only [Moment.principal,Moment.h2,Moment.mass,Moment.e2]
        ring
      _ = 0 := by rw [u,mul_zero]

theorem complete_pair {T : Finset Axis} {a b : Axis} (size : T.card = 3)
    (ne : a ≠ b) (x : a ∈ T) (y : b ∈ T) :
    ∃ c, Separate (a,b,c) ∧ T = Triple.triple (a,b,c) := by
  have u : b ∈ T.erase a := Finset.mem_erase.mpr ⟨Ne.symm ne,y⟩
  have s := Finset.card_erase_add_one x
  have t := Finset.card_erase_add_one u
  obtain ⟨c,k⟩ := Finset.card_eq_one.mp
    (show ((T.erase a).erase b).card = 1 by
      exact Nat.succ.inj (Nat.succ.inj ((congrArg Nat.succ t).trans (s.trans size))))
  have m : c ∈ (T.erase a).erase b := by rw [k]; exact Finset.mem_singleton_self _
  obtain ⟨v,f⟩ := Finset.mem_erase.mp m
  have i := (Finset.mem_erase.mp f).1
  refine ⟨c,⟨ne,Ne.symm i,Ne.symm v⟩,?_⟩
  change T = insert a (insert b ({c}:Finset Axis))
  rw [← k,Finset.insert_erase u,Finset.insert_erase x]

theorem no_two {q : ℂ} {R C : Finset G} {r : Dyad}
    (hq : IsPrimitiveRoot q 22) (live : Live q R C)
    (pp : doubled R = Triple.pair P) (qq : missed R = Triple.pair r)
    (nr : r.1 ≠ r.2) (pq : Disjoint (Triple.pair P) (Triple.pair r))
    (pm : Disjoint (Triple.pair P) (alone R)) (rm : Disjoint (Triple.pair r) (alone R))
    (size : (alone R).card = 2 ∨ (alone R).card = 3)
    (i : (short C).card = 3) (j : (holes C).card = 3)
    (overlap : (short C ∩ holes C).card = 2) : False := by
  obtain ⟨⟨a,b⟩,ne,eq⟩ := picked_pair (short C ∩ holes C) overlap
  have ax : a ∈ short C ∩ holes C := by rw [eq]; simp [Triple.pair]
  have bx : b ∈ short C ∩ holes C := by rw [eq]; simp [Triple.pair]
  obtain ⟨aa,ab⟩ := Finset.mem_inter.mp ax
  obtain ⟨ba,bb⟩ := Finset.mem_inter.mp bx
  obtain ⟨c,st,it⟩ := complete_pair i ne aa ba
  obtain ⟨d,ss,js⟩ := complete_pair j ne ab bb
  have cd : c ≠ d := by
    intro e
    subst d
    rw [it,js,Finset.inter_self,three_card st] at overlap
    exact (by decide : (3:ℕ) ≠ 2) overlap
  have z := necessary hq live P r (a,b,c) (a,b,d) st ss pp qq it js
  exact no_common_pair z st ss cd nr pq pm rm size

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
