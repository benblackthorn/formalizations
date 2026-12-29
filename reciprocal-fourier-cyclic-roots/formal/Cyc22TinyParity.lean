module

public import Cyc22TinyPlace

public section

noncomputable section
namespace Cyc22Tiny11
open scoped BigOperators Classical

/-- Avoidance of the three specified residues by a fourth residue. -/
@[expose] def Across (a d e f : F) : Prop := a ≠ d ∧ a ≠ e ∧ a ≠ f

private theorem spread (Q : F → Prop) (z : Q 0) (u : Q 1)
    (step : ∀ t, Q t → Q (t+t)) : ∀ t, Q t := by
  have h2 : Q 2 := by simpa only [show (1 : F)+1 = 2 by decide] using step 1 u
  have h4 : Q 4 := by simpa only [show (2 : F)+2 = 4 by decide] using step 2 h2
  have h8 : Q 8 := by simpa only [show (4 : F)+4 = 8 by decide] using step 4 h4
  have h5 : Q 5 := by simpa only [show (8 : F)+8 = 5 by decide] using step 8 h8
  have h10 : Q 10 := by simpa only [show (5 : F)+5 = 10 by decide] using step 5 h5
  have h9 : Q 9 := by simpa only [show (10 : F)+10 = 9 by decide] using step 10 h10
  have h7 : Q 7 := by simpa only [show (9 : F)+9 = 7 by decide] using step 9 h9
  have h3 : Q 3 := by simpa only [show (7 : F)+7 = 3 by decide] using step 7 h7
  have h6 : Q 6 := by simpa only [show (3 : F)+3 = 6 by decide] using step 3 h3
  have keys : ∀ t : F, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨
      t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by decide
  intro t
  rcases keys t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact z
  · exact u
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

namespace Place
variable {K : Type} [Field K]

private def hits (K : Type) [Field K] (m a b c : F) : K :=
  (if a=m then 1 else 0) + (if b=m then 1 else 0) + (if c=m then 1 else 0)

private theorem odd (P : Place K) (a b c : F) :
    ∃ m, (m=a ∨ m=b ∨ m=c) ∧ hits K m a b c = 1 := by
  by_cases h : a=b
  · subst b
    refine ⟨c,Or.inr (Or.inr rfl),?_⟩
    unfold hits
    rw [P.cancel]
    simp
  by_cases h' : b=c
  · subst c
    exact ⟨a,Or.inl rfl,by simp [hits,Ne.symm h]⟩
  exact ⟨b,Or.inr (Or.inl rfl),by simp [hits,h,Ne.symm h']⟩

private def wave (P : Place K) (t a b c : F) : K :=
  power P.z (t*a) + power P.z (t*b) + power P.z (t*c)

private theorem double (P : Place K) (t a b c : F) :
    P.wave (t+t) a b c = (P.wave t a b c)^2 := by
  have square (x y : K) : (x+y)^2 = x^2+y^2 := by
    calc (x+y)^2 = x^2+y^2+2*x*y := by ring
         _ = _ := by rw [P.two,zero_mul,zero_mul,add_zero]
  simp only [wave,add_mul,P.plus,square]
  ring

private theorem extract (P : Place K) (m a b c : F) :
    (∑ t : F, P.wave t a b c * power P.z (t*(-m))) = hits K m a b c := by
  simp only [wave,add_mul,Finset.sum_add_distrib,P.pulse,hits]

/-- Opposite parity classes are disjoint. Repetitions inside either triple are allowed. -/
theorem separate (P : Place K) (a b c d e f : F)
    (ha : Across a d e f) (hb : Across b d e f) (hc : Across c d e f) :
    power P.z a + power P.z b + power P.z c ≠
      power P.z d + power P.z e + power P.z f := by
  intro h
  have all : ∀ t, P.wave t a b c = P.wave t d e f := by
    refine spread (fun t => P.wave t a b c = P.wave t d e f) ?_ ?_ ?_
    · simp only [wave,zero_mul]
    · simpa only [wave,one_mul] using h
    intro t ht
    rw [P.double,P.double,ht]
  obtain ⟨m,hm,live⟩ := P.odd a b c
  have dis : Across m d e f := by
    rcases hm with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have dead : hits K m d e f = 0 := by
    simp [hits,Ne.symm dis.1,Ne.symm dis.2.1,Ne.symm dis.2.2]
  have same : hits K m a b c = hits K m d e f := by
    rw [← P.extract m a b c,← P.extract m d e f]
    simp only [all]
  exact one_ne_zero (live.symm.trans (same.trans dead))

end Place
end Cyc22Tiny11
end
