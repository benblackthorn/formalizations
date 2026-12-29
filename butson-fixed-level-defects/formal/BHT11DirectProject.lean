module

public import BHT11DirectResponse

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Sectors

namespace Pairing

variable {G : Type} [AddCommGroup G] [Fintype G] (K : Pairing G)

theorem read_sum {I : Type} [Fintype I] (f : I → G → ℂ) (a : G) :
    K.read (fun x => ∑ i, f i x) a = ∑ i, K.read (f i) a := by
  simp only [read,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem read_diff (f g : G → ℂ) (C : ℂ) (t a : G) :
    K.read (fun x => C * (f x - g (x-t))) a =
      C * (K.read f a - K.pair a t * K.read g a) := by
  rw [← K.translated g t a]
  unfold read
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem read_zero (f : G → ℂ) : (∀ a, K.read f a = 0) ↔ ∀ x, f x = 0 := by
  have z : K.read 0 = 0 := map_zero K.transform
  constructor
  · intro h
    have e : K.read f = K.read 0 := by rw [z]; exact funext h
    exact fun x => congrFun (K.injective e) x
  · intro h
    have e : f = 0 := funext h
    rw [e,z]
    exact fun _ => rfl

end Pairing

variable {q p r : ℕ} {ζ η : ℂ}

/-- Fourier phase with exponent minus the word pairing scaled by the inverse twist. -/
@[expose] def clockPhase (η : ℂ) (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ)
    (c d : Word p r) : ℂ :=
  phase η (-(ρ (↑(u⁻¹) : ZMod q) * dot c d))

/-- Assemble the four frequency coordinates and the two outer sites into one cell. -/
@[expose] def site (a b : ZMod q) (c d : Word p r) (s k : ZMod q) : Cell q p r :=
  ((a,b),(c,d),s,k)

theorem detects (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (u : (ZMod q)ˣ) (a w : ZMod q) (c d : Word p r) :
    (χ.slice r).pair (-a,-c) (w,pulse ρ u d) =
      phase ζ ((-a)*w) * clockPhase η ρ u c d := by
  have e : dot c (pulse ρ u d) = ρ (↑(u⁻¹) : ZMod q) * dot c d := by
    unfold dot pulse
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  change phase ζ ((-a)*w) * phase η (dot (-c) (pulse ρ u d)) = _
  rw [dot_neg,e]; rfl

variable [NeZero q] [NeZero p]

theorem probe_image (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ)
    (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q)) (X : Surface q p r)
    (s a b w : ZMod q) (c d : Word p r) :
    (χ.slice r).read (probe ζ η ρ u n X s b w d) (-a,-c) =
      ∑ k, lead ζ u s (s+tick u b) w k *
        (extract χ X (site a b c d s k) -
          (phase ζ ((-a)*w) * clockPhase η ρ u c d) *
            extract χ X (site a b c d (s+tick u b) k)) := by
  let t := s+tick u b
  let term (k : ZMod q) (U : Slice q p r) := lead ζ u s t w k *
    (stripe χ X s k b d U - stripe χ X t k b d (U-(w,pulse ρ u d)))
  have e : probe ζ η ρ u n X s b w d = (fun U => ∑ k, term k U) :=
    funext (probe_eq χ ρ u n hn X s b w d)
  rw [e,(χ.slice r).read_sum term]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (χ.slice r).read_diff (stripe χ X s k b d) (stripe χ X t k b d)
    (lead ζ u s t w k) (w,pulse ρ u d) (-a,-c)
  rw [detects χ ρ u a w c d] at h
  exact h

end BHT11Direct.Sectors
