module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Span

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Zero modulo an ideal, tested by scalar coordinates. We use this only on
finite free modules; no double-dual identification is assumed. -/
structure Invisible (I : Ideal R) (x : E) : Prop where
  test : ∀ ℓ : E →ₗ[R] R, ℓ x ∈ I

namespace Invisible

variable {I J : Ideal R} {h : R} {x y : E}

theorem mono (hx : Invisible I x) (hIJ : I ≤ J) : Invisible J x :=
  ⟨fun ℓ => hIJ (hx.test ℓ)⟩

theorem add (hx : Invisible I x) (hy : Invisible I y) : Invisible I (x + y) :=
  ⟨fun ℓ => by rw [map_add]; exact I.add_mem (hx.test ℓ) (hy.test ℓ)⟩

theorem sub (hx : Invisible I x) (hy : Invisible I y) : Invisible I (x - y) :=
  ⟨fun ℓ => by rw [map_sub]; exact I.sub_mem (hx.test ℓ) (hy.test ℓ)⟩

theorem map (hx : Invisible I x) (T : E →ₗ[R] E) : Invisible I (T x) :=
  ⟨fun ℓ => hx.test (ℓ.comp T)⟩

theorem scalar (hh : h ∈ I) (x : E) : Invisible I (h • x) := by
  constructor
  intro ℓ
  rw [map_smul, smul_eq_mul, mul_comm]
  exact I.mul_mem_left _ hh

theorem cancel (hx : Invisible I (h • x))
    (hreg : ∀ a : R, h * a ∈ I → a ∈ I) : Invisible I x := by
  constructor
  intro ℓ
  apply hreg
  simpa only [map_smul, smul_eq_mul] using hx.test ℓ

variable {α : Type*} [Fintype α]

theorem of_coord (b : Module.Basis α R E) (hc : ∀ i, b.coord i x ∈ I) :
    Invisible I x := by
  constructor
  intro ℓ
  rw [← b.sum_repr x, map_sum]
  refine I.sum_mem (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]
  exact I.mul_mem_left _ (hc i)

theorem divide (hx : Invisible (Ideal.span {h} ⊔ I) x) (b : Module.Basis α R E) :
    ∃ y : E, Invisible I (x - h • y) := by
  have step (i : α) : ∃ a : R, b.coord i x - h * a ∈ I := by
    obtain ⟨a, c, hc, he⟩ := Ideal.mem_span_singleton_sup.mp (hx.test (b.coord i))
    refine ⟨a, ?_⟩
    rwa [← he, mul_comm h, add_sub_cancel_left]
  choose a ha using step
  refine ⟨b.equivFun.symm a, of_coord b ?_⟩
  intro i
  rw [map_sub, map_smul, b.coord_equivFun_symm, smul_eq_mul]
  exact ha i

end Invisible

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
