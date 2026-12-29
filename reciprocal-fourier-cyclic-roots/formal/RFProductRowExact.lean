module

public import RFProductRowMaps

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductRow

open Module

variable (k : Type*) [Field k] {S : Type*} [CommRing S] [Algebra k S] (t f : S)

theorem injective (ht : ∀ y : S, t * y = 0 → y = 0) :
    Function.Injective (times k t f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [times_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨b, hb⟩ := hx
  have he : a - f * b = 0 := ht _ (by rw [mul_sub, hb, mul_assoc, sub_self])
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨b, sub_eq_zero.mp he⟩

theorem kernel : LinearMap.ker (drop k t f) = LinearMap.range (times k t f) := by
  apply Submodule.ext
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.mem_ker, drop_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, LinearMap.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨Ideal.Quotient.mk _ b, times_mk k t f b⟩
  · rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [times_mk] at hx
    have hd := congrArg (drop k t f) hx
    rw [drop_mk, drop_mk, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self t), zero_mul] at hd
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd.symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductRow
