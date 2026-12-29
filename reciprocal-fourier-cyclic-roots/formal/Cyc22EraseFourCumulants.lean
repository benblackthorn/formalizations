module

public import Cyc22EraseFourRatios

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- These are integer identities. second and third are eight times
the centered elementary functions; there are no implicit divisions. -/
structure Moments {R : Type*} [CommRing R] (x : Digit R) (d k m n : R) : Prop where
  zero : x.k₀ = d
  one : 4*x.k₁ = d*k
  two : 32*x.k₂ = d*(k^2 + 60*m)
  three : 384*x.k₃ = d*(k^3 + 180*k*m + 10800*n)

variable {R : Type*} [CommRing R]

/-- Normalization factor equal to the product of 30, 450 and 4500. -/
@[expose] def density (R : Type*) [CommRing R] : R := 30*450*4500

/-- Pair of jumps at each common node. -/
@[expose] def nodePair (h u : Points R) : ℕ → Ray R := fun k => (h.jump k,u.jump k)

theorem node_moments (h u : Points R) :
    Moments (limbs (nodePair h u)) (density R * h.vand * u.vand)
      (30*h.sum*u.sum) (h.second*u.second) (h.third*u.third) := by
  have read_packet (i j k : ℕ) :
      packet (nodePair h u i) (nodePair h u j) (nodePair h u k) =
        h.alt i j k * u.alt i j k := rfl
  constructor
  · simp only [limbs,read_packet,Points.base,density]
    ring
  · simp only [limbs,read_packet,Points.alt124,density]
    ring
  · simp only [limbs,read_packet,Points.alt125,Points.alt134,Points.second,density]
    ring
  · simp only [limbs,read_packet,Points.alt126,Points.alt135,Points.alt234,
      Points.second,Points.third,density]
    ring

theorem Moments.product {x y : Digit R} {d k m n e l s t : R}
    (a : Moments x d k m n) (b : Moments y e l s t) :
    Moments (fuse x y) (d*e) (k+l) (m+s) (n+t) := by
  constructor
  · change x.k₀*y.k₀ = d*e
    rw [a.zero,b.zero]
  · calc
      _ = x.k₀*(4*y.k₁) + (4*x.k₁)*y.k₀ := by simp only [fuse]; ring
      _ = _ := by rw [a.one,b.one,a.zero,b.zero]; ring
  · calc
      _ = x.k₀*(32*y.k₂) + 2*(4*x.k₁)*(4*y.k₁) + (32*x.k₂)*y.k₀ := by simp only [fuse]; ring
      _ = _ := by rw [a.two,b.two,a.one,b.one,a.zero,b.zero]; ring
  · calc
      _ = x.k₀*(384*y.k₃) + 3*(4*x.k₁)*(32*y.k₂) +
          3*(32*x.k₂)*(4*y.k₁) + (384*x.k₃)*y.k₀ := by simp only [fuse]; ring
      _ = _ := by rw [a.three,b.three,a.two,b.two,a.one,b.one,a.zero,b.zero]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
