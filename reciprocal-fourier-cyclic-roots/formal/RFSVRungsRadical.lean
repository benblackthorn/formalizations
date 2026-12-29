module

public import RFSVRungsStalk
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.Algebra.Polynomial.Div

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

open Polynomial

variable {k R : Type*} [Field k] [CommRing R] [Algebra k[X] R]

/-- Any specialization towards an isolated fibre point, staying over t=0,
is the same prime. No statement about simple geometric points is used. -/
theorem same_zero_prime (Q : Ideal R) [Q.IsPrime] [Algebra.QuasiFiniteAt k[X] Q]
    (hzero : ∀ f : k[X], algebraMap k[X] R f ∈ Q ↔ f.eval 0 = 0)
    (U : Ideal R) [U.IsPrime] (hU : U ≤ Q) (ht : algebraMap k[X] R X ∈ U) :
    U = Q := by
  apply Algebra.QuasiFiniteAt.eq_of_le_of_under_eq (R := k[X]) hU
  refine le_antisymm (Ideal.comap_mono hU) ?_
  intro f hf
  have hd : X - C (0 : k) ∣ f := dvd_iff_isRoot.mpr ((hzero f).mp hf)
  rw [map_zero, sub_zero] at hd
  obtain ⟨g, rfl⟩ := hd
  change algebraMap k[X] R (X * g) ∈ U
  rw [map_mul, mul_comm]
  exact U.mul_mem_left _ ht

/-- Let a prime downstairs in the polynomial ambient lie below the marked
preimage. Containing the equations plus t forces the prime to equal it. -/
theorem same_prepoint (J : Ideal R) (Q : Ideal (R ⧸ J)) [Q.IsPrime]
    [Algebra.QuasiFiniteAt k[X] Q]
    (hzero : ∀ f : k[X], algebraMap k[X] (R ⧸ J) f ∈ Q ↔ f.eval 0 = 0)
    (t : R) (he : Ideal.Quotient.mk J t = algebraMap k[X] (R ⧸ J) X)
    (W : Ideal R) [W.IsPrime] (hW : W ≤ prepoint J Q) (hJ : J ≤ W) (ht : t ∈ W) :
    W = prepoint J Q := by
  let π := Ideal.Quotient.mk J
  have hk : RingHom.ker π ≤ W :=
    fun _ hx => hJ (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx))
  let : (W.map π).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk
  have ht' : algebraMap k[X] (R ⧸ J) X ∈ W.map π := by
    rw [← he]
    exact Ideal.mem_map_of_mem π ht
  have hu := same_zero_prime Q hzero (W.map π) (Ideal.map_le_iff_le_comap.mpr hW) ht'
  calc
    W = (W.map π).comap π := by
      rw [Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective, sup_of_le_left hk]
    _ = prepoint J Q := by rw [hu]

/-- All marked functions have some power in the actual ambient-local special
ideal. The proof contracts each prime of the localized ambient, so it does not
require the *global* special ideal to have only one support point. -/
theorem marked_radical (J : Ideal R) (Q : Ideal (R ⧸ J)) [Q.IsPrime]
    [Algebra.QuasiFiniteAt k[X] Q]
    (hzero : ∀ f : k[X], algebraMap k[X] (R ⧸ J) f ∈ Q ↔ f.eval 0 = 0)
    (t : R) (he : Ideal.Quotient.mk J t = algebraMap k[X] (R ⧸ J) X)
    (x : R) (hx : x ∈ prepoint J Q) :
    algebraMap R (ambient J Q) x ∈
      (localEquations J Q ⊔ Ideal.span {algebraMap R (ambient J Q) t}).radical := by
  let φ := algebraMap R (ambient J Q)
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro V hv
  have : V.IsPrime := hv.2
  have leV := sup_le_iff.mp hv.1
  have hW : V.comap φ ≤ prepoint J Q := by
    intro r hr
    by_contra hn
    have u := IsLocalization.map_units (ambient J Q) (⟨r, hn⟩ : (prepoint J Q).primeCompl)
    exact hv.2.ne_top (V.eq_top_of_isUnit_mem hr u)
  have e := same_prepoint J Q hzero t he (V.comap φ) hW
    (Ideal.map_le_iff_le_comap.mp leV.1) ((Ideal.span_singleton_le_iff_mem V).mp leV.2)
  change x ∈ V.comap φ
  rw [e]
  exact hx

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
