module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Prime

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]

/-- Synchronize the image-kernel shrink and the Zariski main shrink at one
literal denominator in the common image ring, still nonzero at the mark. -/
theorem synchronize_principal_opens
    (q : Ideal S) [q.IsPrime] (f : A →+* S) (j : B →+* S)
    (hs : Function.Surjective f) (a : A) (r : B)
    (ha : f a ∉ q) (hr : j r ∉ q)
    (hf : Function.Bijective (Localization.awayMap f a))
    (hj : Function.Bijective (Localization.awayMap j r)) :
    ∃ (u : A) (v : B), f u = j v ∧ f u ∉ q ∧ j v ∉ q ∧
      Function.Bijective (Localization.awayMap f u) ∧
      Function.Bijective (Localization.awayMap j v) := by
  obtain ⟨y, hy⟩ := hs (j r)
  obtain ⟨c, k, hc⟩ := Localization.awayMap_surjective_iff.mp hj.2 (f a)
  let u := y * (y ^ k * a)
  let v := r * c
  have he : f u = j v := by
    simp only [u, v, map_mul, map_pow, hy, hc]
  have hv : j v ∉ q := by
    change j (r * c) ∈ q.primeCompl
    rw [map_mul, hc]
    exact q.primeCompl.mul_mem hr (q.primeCompl.mul_mem (q.primeCompl.pow_mem hr k) ha)
  have hu : f u ∉ q := by rw [he]; exact hv
  have da : a ∣ u := ⟨y * y ^ k, by dsimp only [u]; rw [← mul_assoc, mul_comm _ a]⟩
  exact ⟨u, v, he, hu, hv, Localization.awayMap_bijective_of_dvd f da hf,
    Localization.awayMap_bijective_of_dvd j (show r ∣ v from ⟨c, rfl⟩) hj⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
