module

public import Cyc22EraseWallGate
public import Cyc22TinyTwoEquations

public section

noncomputable section
namespace Cyc22Tiny11.Orbit.PairGate
open scoped BigOperators Classical
open TwoHits

variable {K : Type} [Field K] {V : Layers} {c : Bool → F → K}
variable {p : F → Bool} {s t l m : F}

/-- Two specified repeated keys and two distinct omitted keys in the layered support. -/
structure Marks (V : Layers) (s t l m : F) : Prop where
  diff : s ≠ t
  apart : l ≠ m
  rep : ∀ x, V false x ∧ V true x ↔ x = s ∨ x = t
  first : ¬ V false l ∧ ¬ V true l
  last : ¬ V false m ∧ ¬ V true m

/-- The signed column adjustment has already been made over the original
field. No division by two is made here, in the residue field. -/
theorem two_terms (P : Place K) (mark : Marks V s t l m)
    (off : ∀ b x, ¬ V b x → c b x = 0) (b : Bool) (a : F) :
    adjusted P.z V c b a = transform P.z (ordinary V c) a +
      (if b then entry P.z a s * c true s else 0) +
      (if b then entry P.z a t * c true t else 0) := by
  let f : F → K := fun x => if b then entry P.z a x * c true x else 0
  unfold adjusted
  rw [← Finset.sum_add_distrib]
  trans ∑ x : F, (entry P.z a x * ordinary V c x +
    (if x = s then f s else 0) + (if x = t then f t else 0))
  · refine Finset.sum_congr rfl ?_
    intro x _
    by_cases h : x = s
    · subst x
      have hs := ((mark.rep s).mpr (Or.inl rfl)).1
      cases b <;> simp [ordinary,initial,f,hs,mark.diff]
    by_cases g : x = t
    · subst x
      have ht := ((mark.rep t).mpr (Or.inr rfl)).1
      cases b <;> simp [ordinary,initial,f,ht,Ne.symm mark.diff]
    by_cases v : V false x
    · have z := off true x (fun u => ((mark.rep x).mp ⟨v,u⟩).elim h g)
      simp [ordinary,initial,v,z,h,g]
    · simp [ordinary,initial,v,h,g,mul_add]
  · simp [Finset.sum_add_distrib,transform,f]

theorem missing_eq (P : Place K) (mark : Marks V s t l m)
    (off : ∀ b x, ¬ V b x → c b x = 0)
    (rows : ∀ a, adjusted P.z V c (p a) a = 0)
    (h : F) (hole : ¬ V false h ∧ ¬ V true h) :
    value P.z p (s-h) * c true s + value P.z p (t-h) * c true t = 0 := by
  have e (a i : F) :
      entry P.z (-h) a * (if p a then entry P.z a i * c true i else 0) =
        (if p a then power P.z ((i-h)*a) else 0) * c true i := by
    cases p a
    · simp
    · simp only [ite_true, entry, ← mul_assoc, ← P.plus]
      rw [show -h*a+a*i = (i-h)*a by ring]
  have eq : transform P.z (transform P.z (ordinary V c)) (-h) +
      value P.z p (s-h) * c true s + value P.z p (t-h) * c true t = 0 := by
    unfold value
    change (∑ a : F, entry P.z (-h) a * transform P.z (ordinary V c) a) + _ + _ = 0
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a _
    rw [← e a s, ← e a t, ← mul_add, ← mul_add, ← two_terms P mark off,
      rows a, mul_zero]
  have z : ordinary V c h = 0 := by
    simp [ordinary,initial,hole.1,off false h hole.1,off true h hole.2]
  rwa [P.inverse,z,zero_add] at eq

theorem active (P : Place K) (mark : Marks V s t l m)
    (live : c ≠ 0) (off : ∀ b x, ¬ V b x → c b x = 0)
    (rows : ∀ a, adjusted P.z V c (p a) a = 0)
    (hs : c true s = 0) (ht : c true t = 0) : False := by
  have e : transform P.z (ordinary V c) = 0 := by
    funext a
    have z := rows a
    rw [two_terms P mark off] at z
    simpa [hs,ht] using z
  have z (i : F) : ordinary V c i = 0 := by
    rw [← P.inverse (ordinary V c) i,e,transform_zero]
  apply live
  funext b i
  change c b i = 0
  by_cases h : V false i
  · cases b
    · simpa [ordinary,initial,h] using z i
    · by_cases y : V true i
      · rcases (mark.rep i).mp ⟨h,y⟩ with rfl | rfl
        · exact hs
        · exact ht
      · exact off _ _ y
  · cases b
    · exact off _ _ h
    · simpa [ordinary,initial,h,off false i h] using z i

end Cyc22Tiny11.Orbit.PairGate
end
