module

public import ConductorDescent.Interval.ThirdOrigins
import ConductorDescent.Interval.StarProjection
import ConductorDescent.Interval.FibreBounds

/-!
# The quotient selected by a binary mask

With masks of sizes 14 and 21, one quotient has a prescribed second
moment. With two masks of size 14, every quotient of order three does.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {π : G →* Nine.Three} {p : Shape} {ε : Bool}

omit [Group G] in
private theorem source_card {m : Fin 7 → ℕ} (h : Uniform (adjoin a) m) :
    (source a).card + 1 = m 0 * 7 := by
  simpa [source] using h.grades 0

theorem Binary.mixed (s : Binary p) (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (l : counts p.1 1 0 = 2) (r : counts p.2 1 0 = 1) :
    ∃ π : G →* Nine.Three, Function.Surjective π ∧
      profile π (source a) + profile π (source b) = 115 := by
  have x : (source a).card = 13 := by have := source_card h.left; omega
  have y : (source b).card = 6 := by have := source_card h.right; omega
  obtain ⟨π,onto,t⟩ := Star.projection (S := (source a)ᶜ) (T := (source b)ᶜ) n
    (by rw [card_compl, n, x]) (by rw [card_compl, n, y]) (s.cuts h)
  change profile π (source a)ᶜ + profile π (source b)ᶜ = 259 at t
  refine ⟨π,onto,?_⟩
  have := profile_compl n onto (source a)
  have := profile_compl n onto (source b)
  omega

theorem Binary.even (s : Binary p) (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (l : counts p.1 1 0 = 2) (r : counts p.2 1 0 = 2) (onto : Function.Surjective π) :
    profile π (source a) + profile π (source b) = 122 := by
  have x : (source a).card = 13 := by have := source_card h.left; omega
  have y : (source b).card = 13 := by have := source_card h.right; omega
  have t := profile_squares (p := 7) (S := (source a)ᶜ) (T := (source b)ᶜ) n
    (by rw [card_compl, n, x]) (by rw [card_compl, n, y]) (s.cuts h) π
  rw [width n onto] at t
  change profile π (source a)ᶜ + profile π (source b)ᶜ = 140 at t
  have := profile_compl n onto (source a)
  have := profile_compl n onto (source b)
  omega

theorem retained (h : Oriented a b p ε) (n : Fintype.card G = 27)
    (v : Valid p.1) (w : Valid p.2) (onto : Function.Surjective π) {N : ℕ}
    (sum : profile π (source a) + profile π (source b) = N) :
    ∃ c d, Oriented c d p ε ∧
      let x := read (table π (grade ∘ c)) p.1
      let y := read (table (view π ε) (grade ∘ d)) p.2
      (x,y) ∈ pool p ∧ square x.1 + square y.1 = N := by
  obtain ⟨u,l⟩ := origins onto a p.1.2.1
  obtain ⟨z,r⟩ := origins (view_onto onto ε) b p.2.2.1
  have g := h.rebase u z
  refine ⟨_,_,g,pool_read (g.diagram n onto) v w l r,?_⟩
  simp only [square_origin, profile_view, sum]

end ConductorDescent.Interval.Third
