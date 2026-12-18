module

public import ConductorDescent.Interval.Small.Eleven.Traversal

/-!
# No nonempty wave passes the integral tests
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
open scoped Fin.CommRing

variable {D : ℕ} [NeZero D]
variable {W : G → ℂ} {g : Fin 11 ≃ G}
variable {C : Grid D} {e : Word D} {j b : Fin D}
variable {c R : Data} {P : Pairs} {T : Trials D}


theorem Wave.five_zero (h : Wave k q A B W) (code : Encodes g e W) (sy : Symmetric e)
    (ok : Tested D c R P T) (large : 1 < D) :
    lineValue D R (index D (e 1)) + lineValue D R (index D (e 2)) +
      lineValue D R (index D (e 3)) + lineValue D R (index D (e 4)) +
      lineValue D R (index D (e 5)) = 0 := by
  let u : Fin D := ⟨1,large⟩
  have unit : u.val.Coprime D := Nat.coprime_one_left _
  have zero := h.null_score code ok.balanced unit
  rw [half_score _ sy] at zero
  simp only [zero_mul,ok.entry] at zero
  exact (mul_eq_zero.mp zero).resolve_left (by decide)

theorem Wave.no_loss (h : Wave k q A B W) (cg : Chart g) (code : Encodes g e W)
    (sy : Symmetric e) (ok : Tested D c R P T) (p : Fin 11 × Fin D) (hp : p ∈ T) :
    violation D R (index D (e 1)) (index D (e 2)) (index D (e 3)) (index D (e 4))
      (index D (e 5)) p.1 p.2 ≠ true := by
  obtain ⟨ha,hb⟩ := ok.units p hp
  have bound := h.nonneg cg code ok.balanced hb p.1 ha
  rw [half_score _ sy,ok.dots_eq,ok.multiple,ok.multiple,ok.multiple,ok.multiple,
    ok.entry,← mul_assoc] at bound
  rw [violation,ne_eq,decide_eq_true_eq]
  exact not_lt.mpr bound

theorem Wave.impossible (h : Wave k q A B W) (some : (live W).Nonempty)
    (alphabet : AllLetters D (terms W)) (ok : Tested D c R P T) (large : 1 < D) : False := by
  obtain ⟨g,cg⟩ := chart h.size
  obtain ⟨e,code,sy⟩ := h.code alphabet cg
  have sum := h.five_zero code sy ok large
  rcases ok.complete _ _ _ _ _ sum with ⟨h1,h2,h3,h4,h5⟩ | ⟨p,hp,bad⟩
  · obtain ⟨t,ht⟩ := some
    obtain ⟨x,rfl⟩ := g.surjective t
    apply member.mp ht
    rw [code,sy.empty h1 h2 h3 h4 h5]
    rfl
  exact h.no_loss cg code sy ok p hp bad

end ConductorDescent.Interval.Small.ElevenSites
