module

public import ConductorDescent.NineMotion.Middle.Seeds
public import ConductorDescent.NineMotion.Middle.Catalogue
import ConductorDescent.NineMotion.Capacity.Normalize
import ConductorDescent.Applications.ReflectedCounts
import Mathlib.Algebra.Field.ZMod

/-!
# Choosing the smaller mask in each row

Swap the two masks and reflect them simultaneously. This
preserves both the pooled profile and the directed comparison.
Then use one affine change to place the first mask in the
catalogue of four- and five-element sets.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open OddCatalog Triples Finset

/-- Sizes in an oriented second row. -/
@[expose] def allowed (c e : ℕ) : Prop :=
  (c = 4 ∨ c = 5) ∧ (e = 5 ∨ e = 10 ∨ (c = 5 ∧ e = 9))

variable {S T U V : Mask} {a : Site} {p q : ℕ}

private theorem swap (S T : Mask) (d : Site) :
    score (reflectedMask 0 T) (reflectedMask 0 S) d = score S T d := by
  rw [score,reflect_table,reflect_table,reflect_table,add_comm,score]
  omega

private theorem separated (h : Disjoint S T) :
    Disjoint (reflectedMask 0 T) (reflectedMask 0 S) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  exact disjoint_left.mp h hv (sub_right_injective he ▸ hu)

private theorem orient (h : ProductSize S T p q) (ht : p+q ≤ 3) :
    ∃ A B : Mask, allowed A.card B.card ∧ Disjoint A B ∧
      size A B = size S T ∧ ∀ d, score A B d = score S T d := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,hh⟩ := h
  by_cases hl : S.card ≤ T.card
  · exact ⟨S,T,by unfold allowed; omega,hh,rfl,fun _ => rfl⟩
  refine ⟨reflectedMask 0 T,reflectedMask 0 S,?_,separated hh,?_,swap S T⟩
  · simp only [allowed,reflected_size]
    omega
  simp only [size,reflected_size,add_comm]

theorem change_score (ha : a ≠ 0) (b : Site) (A B : Mask) (d : Site) :
    score (pull a b A) (pull a b B) d = score A B (a*d) := by
  have he := Capacity.change_count ha 0 b d A B
  rw [zero_add,add_zero] at he
  rw [score,pull_lag ha,pull_lag ha,he,score]

/-- A concrete row and a dilated profile, before removing either. -/
structure Match (i r : ℕ) (d : Site) (T U V : Mask) : Prop where
  seed_lt : i < 183
  entry_lt : r < 113
  nonzero : d ≠ 0
  five : T.card = 5
  apart : Disjoint (seed i) T
  other : allowed U.card V.card
  size_eq : Catalogue.mass r = size (seed i) T + size U V
  value : ∀ t, 5 * rotate (Catalogue.model r) d t + (Catalogue.mass r - 15) =
    score (seed i) T t + score U V t

theorem normalize (h : ProductSize S T 1 1) (g : ProductSize U V p q) (hl : p+q ≤ 3)
    {v : Weights} (hc : Catalogue.Listed (size S T + size U V) v)
    (hv : ∀ t, 5 * v t + (size S T + size U V - 15) = score S T t + score U V t) :
    ∃ i r d B C D, Match i r d B C D := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨A,B,hb,ha,hm,he⟩ := orient h (by decide)
  obtain ⟨C,D,hd,_,hn,hf⟩ := orient g hl
  obtain ⟨r,hr,hs,u,hu,rfl⟩ := hc
  obtain ⟨i,hi,a,b,hw,hw'⟩ := cover hb.1
  have hB : B.card = 5 := by
    have := h.first.upper
    have := h.second.upper
    unfold size at hm
    unfold allowed at hb
    omega
  let x := a⁻¹
  let y := -b/a
  have hx : x ≠ 0 := inv_ne_zero hw
  have hA : pull x y A = seed i := by
    rw [← hw',pull_twice,show a*x=1 from mul_inv_cancel₀ hw,
      show a*y+b=0 by rw [show y = -b / a from rfl,mul_div_cancel₀ _ hw,neg_add_cancel],
      pull_id]
  refine ⟨i,r,u*x,pull x y B,pull x 0 C,pull x 0 D,hi,hr,mul_ne_zero hu hx,
    (pull_card hx _ _).trans hB,?_,?_,?_,?_⟩
  · rw [← hA]
    exact disjoint_left.mpr fun _ ht hz => disjoint_left.mp ha (pull_mem.mp ht) (pull_mem.mp hz)
  · rwa [pull_card hx,pull_card hx]
  · rw [← hA]
    simp only [size,pull_card hx]
    exact hs.trans (congrArg₂ (· + ·) hm.symm hn.symm)
  intro t
  rw [← hA,change_score hx,change_score hx,he,hf,hs]
  simpa only [rotate,mul_assoc] using hv (x*t)

end ConductorDescent.NineMotion.Middle.Pairs
