module

public import Cyc22LiveKernel
public import Cyc22ProductFourier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm

public section

/- Opposite means (Vᶜ,Aᶜ) here. Complex conjugation is essential.
   This is not the moving-boundary map (−Vᶜ,Aᶜ). -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary
open scoped ComplexConjugate

variable {q : ℂ} {A V : Finset G} {f : G → ℂ}

theorem wave_twice (hq : IsPrimitiveRoot q 22) (f : G → ℂ) (i : G) :
    wave q (wave q f) i = 22 * f (-i) :=
  Cycle.twice hq f i

theorem wave_scale (q c : ℂ) (f : G → ℂ) (i : G) :
    wave q (fun j => c * f j) i = c * wave q f i := by
  unfold wave
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

theorem scale_fault (c : ℂ) (h : Fault q A V f) :
    Fault q A V (fun j => c * f j) := by
  constructor
  · intro i hi
    simp only [h.1 i hi, mul_zero]
  · intro i hi
    rw [wave_scale, h.2 i hi, mul_zero]

private theorem reflect (hq : IsPrimitiveRoot q 22) (i j : G) :
    conj (coeff q i j) = coeff q (-i) j := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (by decide : 22 ≠ 0)
  have h : coeff q i j * conj (coeff q i j) = 1 := by
    rw [Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq]
    simp [coeff, hn]
  have he := Cycle.ker_merge (R := ℂ) hq i j (-i) j 0 0 (by ring)
  change coeff q i j * coeff q (-i) j = coeff q 0 0 at he
  have hk : coeff q i j * coeff q (-i) j = 1 :=
    he.trans (by simp [coeff])
  calc
    _ = (coeff q i j * coeff q (-i) j) * conj (coeff q i j) := by rw [hk, one_mul]
    _ = (coeff q i j * conj (coeff q i j)) * coeff q (-i) j := mul_right_comm _ _ _
    _ = _ := by rw [h, one_mul]

private theorem double_conj (c : ℂ) : conj (conj c) = c := by
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, neg_neg]

theorem conj_ne (c : ℂ) : conj c ≠ 0 ↔ c ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (map_zero _)
  · intro h he
    apply h
    rw [← double_conj c, he, map_zero]

/-- Complex conjugate of the Fourier value at a selected site. -/
@[expose] def N (q : ℂ) (f : G → ℂ) (i : G) : ℂ := conj (wave q f i)

theorem wave_N (hq : IsPrimitiveRoot q 22) (f : G → ℂ) (i : G) :
    wave q (N q f) i = 22 * conj (f i) := by
  calc
    _ = conj (wave q (wave q f) (-i)) := by
      simp only [N, wave, map_sum, map_mul, reflect hq, neg_neg]
    _ = _ := by rw [wave_twice hq, neg_neg, map_mul, map_ofNat]

theorem N_square (hq : IsPrimitiveRoot q 22) (f : G → ℂ) (i : G) :
    N q (N q f) i = 22 * f i := by
  change conj (wave q (N q f) i) = _
  rw [wave_N hq, map_mul, map_ofNat, double_conj]

theorem N_ne (hq : IsPrimitiveRoot q 22) (nf : f ≠ 0) : N q f ≠ 0 := by
  intro e
  apply nf
  funext i
  have he := N_square hq f i
  rw [e, show N q 0 i = 0 by simp [N, wave]] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem opposite (hq : IsPrimitiveRoot q 22) (h : Fault q A V f) :
    Fault q Vᶜ Aᶜ (N q f) := by
  constructor
  · intro i hi
    have ha : i ∈ A := by simpa using hi
    rw [N, h.2 i ha, map_zero]
  · intro i hi
    rw [wave_N hq, h.1 i (Finset.mem_compl.mp hi), map_zero, mul_zero]

theorem opposite_image (hq : IsPrimitiveRoot q 22) (A V : Finset G) :
    N q '' {f | Fault q A V f} = {g | Fault q Vᶜ Aᶜ g} := by
  apply Set.ext
  intro g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact opposite hq (show Fault q A V f from hf)
  · intro hg
    change Fault q Vᶜ Aᶜ g at hg
    let u : G → ℂ := fun i => (22 : ℂ)⁻¹ * g i
    have hu : Fault q Vᶜ Aᶜ u := scale_fault _ hg
    have hf := opposite hq hu
    rw [compl_compl, compl_compl] at hf
    refine ⟨N q u, hf, ?_⟩
    funext i
    rw [N_square hq]
    change (22 : ℂ) * ((22 : ℂ)⁻¹ * g i) = g i
    rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (22 : ℂ) ≠ 0), one_mul]

end Cyc22.LengthInterface.Boundary
end
