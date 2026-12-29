module

public import Cyc22ProductRun
public import Cyc22ProductFourier

public section

/- Literal chart shape: only the 21 nonzero-index equations are put in
   the quotient. The missing gradient is recovered by Euler pairing. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical
variable {q : ℂ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- Normalized position and reciprocal identities with the off-origin Fourier equations. -/
@[expose] def ChartOK (q : ℂ) (X D T : G → R) : Prop :=
  X 0 = 1 ∧ (∀ i, X i * D i = 1) ∧ (∀ j, ft q X j * T j = 1) ∧
    ∀ i : G, i ≠ 0 → ft q T i = D i

theorem euler (X D T : G → R) (h : ChartOK q X D T) : ft q T = D := by
  obtain ⟨h0, hd, ht, hg⟩ := h
  have hs : (∑ i : G, X i * (ft q T i - D i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, pairing, ht, hd, sub_self]
  have gone (i : G) (_ : i ∈ (Finset.univ : Finset G)) (hi : i ≠ 0) :
      X i * (ft q T i - D i) = 0 := by rw [hg i hi, sub_self, mul_zero]
  rw [Finset.sum_eq_single_of_mem (0 : G) (Finset.mem_univ _) gone, h0,
    one_mul, sub_eq_zero] at hs
  funext i
  by_cases hi : i = 0
  · rw [hi, hs]
  exact hg i hi

omit [Algebra ℂ R] in
theorem corr_from_word (v : G → R) (hv : WordOK v) :
    corr (pre v) (tail v) = impulse := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [corr, pre_tail v hv.1, impulse, G, ZMod.card, nsmul_eq_mul]
  rw [impulse, ite_eq_right hk, ← hv.2 k hk]
  apply Finset.sum_congr rfl
  intro i _
  have he := read_run v hv.1 i k.val
  rw [ZMod.natCast_zmod_val] at he
  exact he

theorem frequency_unit (hq : IsPrimitiveRoot q 22) (v : G → R) (hv : WordOK v) (j : G) :
    ft q (pre v) j * backwards q (tail v) j = 1 := by
  have h := (corr_iff hq (pre v) (tail v)).mp (corr_from_word v hv) j
  rw [backwards, mul_left_comm, h]
  simpa only [mul_one] using cancel_order (1 : R)

theorem chart_from_word (hq : IsPrimitiveRoot q 22) (v : G → R) (hv : WordOK v) :
    ChartOK q (pre v) (tail v) (backwards q (tail v)) := by
  refine ⟨pre_zero v, pre_tail v hv.1, frequency_unit hq v hv, ?_⟩
  intro i _
  rw [ft_backwards hq]

theorem corr_from_chart (hq : IsPrimitiveRoot q 22) (X D T : G → R)
    (h : ChartOK q X D T) : corr X D = impulse := by
  apply (corr_iff hq X D).mpr
  intro j
  have he := euler X D T h
  have hft : ft q D (-j) = 22 * T j := by
    rw [← he, twice hq, neg_neg]
  rw [hft, mul_left_comm, h.2.2.1 j, mul_one]

theorem word_from_chart (hq : IsPrimitiveRoot q 22) (X D T : G → R)
    (h : ChartOK q X D T) : WordOK (ratio X D) := by
  constructor
  · rw [← full, telescope X D h.2.1, ZMod.natCast_self, zero_add, h.2.1]
  · intro k hk
    calc
      _ = corr X D k := by
        unfold corr
        apply Finset.sum_congr rfl
        intro i _
        rw [telescope X D h.2.1, ZMod.natCast_zmod_val]
      _ = _ := by rw [corr_from_chart hq X D T h, impulse, ite_eq_right hk]

theorem pre_ratio (X D T : G → R) (h : ChartOK q X D T) :
    pre (ratio X D) = X := by
  have hD : D 0 = 1 := by simpa only [h.1, one_mul] using h.2.1 0
  funext i
  rw [pre, telescope X D h.2.1, zero_add, ZMod.natCast_zmod_val, hD, mul_one]

theorem tail_ratio (hq : IsPrimitiveRoot q 22) (X D T : G → R) (h : ChartOK q X D T) :
    tail (ratio X D) = D := by
  have hword := word_from_chart hq X D T h
  funext i
  have hd := pre_tail (ratio X D) hword.1 i
  rw [pre_ratio X D T h] at hd
  calc
    _ = (X i * D i) * tail (ratio X D) i := by rw [h.2.1, one_mul]
    _ = (X i * tail (ratio X D) i) * D i := mul_right_comm _ _ _
    _ = D i := by rw [hd, one_mul]

theorem restore_frequency (hq : IsPrimitiveRoot q 22) (X D T : G → R)
    (h : ChartOK q X D T) : backwards q (tail (ratio X D)) = T := by
  rw [tail_ratio hq X D T h, ← euler X D T h, backwards_ft hq]

end Cyc22.LengthInterface.Cycle
end
