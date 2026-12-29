module

public import RFC2pDigitsCharge
public import RFC2pNewtonCyclotomicBound
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Divisibility.Hom

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]
variable {p t d : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

theorem rational_norm (ht : p = 2*t+1) (m : ℕ) :
    integralNorm K (m : 𝓞 K) = m^(2*t) := by
  have he := integralNorm_embeddings (K := K) (m : 𝓞 K)
  simp only [map_natCast,Complex.norm_natCast,Finset.prod_const,
    Finset.card_univ,embedding_count (K := K) ht] at he
  exact_mod_cast he

/-- Use the strict comparison d<p, not merely d≤p. The norm of
the integer factor contributes 2t powers for each whole digit. -/
theorem proper_zero {w : K} (hw : IsPrimitiveRoot w p)
    (ht : p = 2*t+1) (hd : 0 < d) (hlt : d < p)
    (A : Matrix (Fin d) (Fin d) (𝓞 K))
    (ha : ∀ σ : K →ₐ[ℚ] ℂ, ∀ i j, ‖complexEmbedding σ (A i j)‖ = 1)
    (hdiv : (hw.toInteger-1)^weight d t * (p : 𝓞 K)^digits t ∣ A.det) :
    A.det = 0 := by
  by_contra hne
  have hbig := hp.out.one_lt
  have ht' : 0 < t := by omega
  have hupper := conjugate_bound (p := d) (integralNorm K) complexEmbedding
    (embedding_count (K := K) ht) integralNorm_embeddings A ha le_rfl
  have hdiv' := map_dvd (integralNorm K) hdiv
  rw [map_mul,map_pow,integralNorm_uniformizer hw (by omega : p ≠ 2),
    map_pow,rational_norm (K := K) ht,← pow_mul,← pow_add] at hdiv'
  have hpos : 0 < integralNorm K A.det :=
    Nat.pos_of_ne_zero fun h => hne (integralNorm_pos_direction A.det h)
  have hlow : p^(d*t) ≤ integralNorm K A.det :=
    (Nat.pow_le_pow_right hp.out.pos (budget d t)).trans (Nat.le_of_dvd hpos hdiv')
  exact (Nat.pow_lt_pow_left hlt (Nat.mul_pos hd ht').ne').not_ge (hlow.trans hupper)

omit [IsCyclotomicExtension {p} ℚ K] in
theorem raw_absolute {w : K} (hw : IsPrimitiveRoot w p) {a b : ℕ}
    {β : Type*} (r u : ℕ → ℕ) (v l : β → ℕ)
    (σ : K →ₐ[ℚ] ℂ) (i : Fin a ⊕ Fin b) (j : β) :
    ‖complexEmbedding σ
      (raw a b (fun k => hw.toInteger ^ r k) (fun k => hw.toInteger ^ u k)
        v (fun c => (-1) ^ l c) i j)‖ = 1 := by
  have hn : ‖complexEmbedding σ hw.toInteger‖ = 1 := by
    refine Complex.norm_eq_one_of_pow_eq_one ?_ hp.out.ne_zero
    rw [← map_pow,hw.toInteger_isPrimitiveRoot.pow_eq_one,map_one]
  cases i <;> simp [raw,norm_pow,hn]

end

end Legendre.Kary.Signed.C2pNewton.Digits
