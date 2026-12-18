module

public import ConductorDescent.Interval.Peak.Placement

/-!
# Even nonzero differences inside a triple of sites
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {d : ℤ} {i : Fin 3}
  {R S : Slots p (Fin 3) G}

/-- Exactly two full blocks are odd. -/
@[expose] def Two (a : Fin 3 → ℤ) := (oddSites a).card = 2

/-- A change of height with no change of parity. -/
@[expose] def change (d : ℤ) : Prop := Even d ∧ d ≠ 0

/-- Number of sites where translation by t changes the height by a nonzero even amount. -/
@[expose] noncomputable def changes (R : Slots p (Fin 3) G) (a : Fin 3 → ℤ) (t : G) :=
  (univ.filter fun x => change (gap a (R.slot x) (R.slot (x*t)))).card

theorem changes_dvd (dv : Slots.Divisible R S a b) (t : G) :
    p ∣ changes R a t + changes S b t := by
  let f : G ⊕ G → ℤ := Sum.elim
    (fun x => gap a (R.slot x) (R.slot (x*t))) (fun x => gap b (S.slot x) (S.slot (x*t)))
  have card (P : ℤ → Prop) [DecidablePred P] :
      (univ.filter (fun z => P (f z))).card =
      (univ.filter (fun x => P (gap a (R.slot x) (R.slot (x*t))))).card +
      (univ.filter (fun x => P (gap b (S.slot x) (S.slot (x*t))))).card := by
    rw [card_filter,Fintype.sum_sum_type,card_filter,card_filter]
    rfl
  rw [changes,changes,← card change,card_eq_sum_card_image f]
  apply Finset.dvd_sum
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have hc : change (f x) := (mem_filter.mp hx).2
  have same : {z ∈ univ.filter (fun i => change (f i)) | f z = f x} =
      univ.filter (fun i => f i = f x) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨e.symm ▸ hc,e⟩⟩
  rw [same,card (fun v => v = f x)]
  have h := dv _ hc.2 t
  unfold Slots.terms at h
  convert h using 1
  congr 1 <;> apply congrArg Finset.card <;> ext z <;> simp

theorem split (h : Two a) (o : Odd (a i)) (unique : ∀ j, a j = a i → j = i)
    (u v : Fin 3) :
    change (a u - a v) ↔
      u = i ∧ Odd (a v) ∧ v ≠ i ∨ Odd (a u) ∧ u ≠ i ∧ v = i := by
  have isolated {x y : Fin 3} (ox : ¬ Odd (a x)) (oy : ¬ Odd (a y)) : x = y := by
    have c : ((oddSites a)ᶜ).card = 1 := by
      rw [card_compl,show (oddSites a).card = 2 from h,Fintype.card_fin]
    obtain ⟨k,hk⟩ := card_eq_one.mp c
    have one {z : Fin 3} (oz : ¬ Odd (a z)) : z = k := by
      rw [← mem_singleton,← hk]
      exact mem_compl.mpr fun m => oz (mem_filter.mp m).2
    exact (one ox).trans (one oy).symm
  have pair {x y : Fin 3} (ox : Odd (a x)) (oy : Odd (a y)) (ne : x ≠ y) : x = i ∨ y = i := by
    have m {z : Fin 3} (oz : Odd (a z)) : z ∈ oddSites a := mem_filter.mpr ⟨mem_univ _,oz⟩
    have eq : ({x,y} : Finset (Fin 3)) = oddSites a := by
      exact eq_of_subset_of_card_le (insert_subset (m ox) (singleton_subset_iff.mpr (m oy)))
        (by rw [card_insert_of_notMem (by simpa using ne),card_singleton];exact le_of_eq h)
    have hz := m o
    rw [← eq,mem_insert,mem_singleton] at hz
    exact hz.imp Eq.symm Eq.symm
  constructor
  · rintro ⟨ev,nz⟩
    have ne : u ≠ v := by rintro rfl;exact nz (sub_self _)
    have same : Odd (a u) ↔ Odd (a v) := by
      rw [Int.even_iff] at ev
      rw [Int.odd_iff,Int.odd_iff]
      omega
    have ou : Odd (a u) := by
      by_contra bad
      exact ne (isolated bad (mt same.mpr bad))
    rcases pair ou (same.mp ou) ne with rfl | rfl
    · exact .inl ⟨rfl,same.mp ou,ne.symm⟩
    exact .inr ⟨ou,ne,rfl⟩
  rintro (⟨rfl,ov,ne⟩|⟨ou,ne,rfl⟩)
  · exact ⟨o.sub_odd ov,fun e => ne (unique _ (sub_eq_zero.mp e).symm)⟩
  exact ⟨ou.sub_odd o,fun e => ne (unique _ (sub_eq_zero.mp e))⟩

end Balanced

end ConductorDescent.Interval.Peak
