module

public import Cyc22EraseDerivPairs

public section

/- Let modCut be reduction by the 67 replacement equations.
   First kill P_L E_L by the fixed pairing, then P_L E_I by
   the moving pairing. The same scalar clears the whole raw ideal. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem lone_sum {S : Type} [CommRing S] (v : G → S) (i : G)
    (h : ∀ j, j ≠ i → v j = 0) : (∑ j, v j) = v i := by
  calc
    _ = ∑ j, if j = i then v i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j = i
      · rw [ite_eq_left e,e]
      · rw [ite_eq_right e,h j e]
    _ = _ := by simp

/-- Quotient map modulo the trimmed equations. -/
abbrev modCut (c : Choice q k h w) : Poly →ₐ[ℂ] (Poly ⧸ cut c) :=
  Ideal.Quotient.mkₐ ℂ (cut c)

variable (c : Choice q k h w)

theorem zero_tag (i : Tag) : modCut c (trimmed c i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

theorem zero_clear : modCut c (clearedRow c) = 0 := zero_tag c (.inl ())
theorem zero_freq (j : G) : modCut c (equation c (.freq j)) = 0 :=
  zero_tag c (.inr (.inr (.inl j)))
theorem zero_ann (i : G) : modCut c (equation c (.annihilate i)) = 0 :=
  zero_tag c (.inr (.inr (.inr i)))
theorem zero_other (i : G) (hl : i ≠ c.L) (hi : i ≠ c.I) :
    modCut c (equation c (.time i)) = 0 := by
  have e := zero_tag c (.inr (.inl i))
  rw [trimmed,ite_eq_right hl,ite_eq_right hi] at e
  exact e

theorem cleared_light (m : Marks q k h w) :
    modCut c (lp q k w c.L) * modCut c (equation c (.time c.L)) = 0 := by
  have e := congrArg (modCut c) (fixed_rows c m)
  simp only [map_add,map_sum,map_mul,zero_freq c,zero_ann c,zero_clear c,
    mul_zero,Finset.sum_const_zero,add_zero] at e
  have awayL (i : G) (hi : i ≠ c.L) :
      modCut c (lp q k w i) * modCut c (equation c (.time i)) = 0 := by
    by_cases z : i = c.I
    · rw [z,lp_heavy m c.I (gauge_sep c m).1,map_zero,zero_mul]
    · rw [zero_other c i hi z,mul_zero]
  exact (lone_sum _ c.L awayL).symm.trans e

theorem cleared_time (m : Marks q k h w) (i : G) :
    modCut c (lp q k w c.L) * modCut c (equation c (.time i)) = 0 := by
  have awayI (n : G) (hi : n ≠ c.I) :
      modCut c (lp q k w c.L) * modCut c (equation c (.time n)) = 0 := by
    by_cases z : n = c.L
    · rw [z,cleared_light c m]
    · rw [zero_other c n z hi,mul_zero]
  by_cases z : i = c.I
  · have e := congrArg (modCut c) (total_rows c)
    simp only [map_add,map_sum,map_mul,zero_freq c,zero_ann c,
      mul_zero,Finset.sum_const_zero,add_zero] at e
    rw [z,← lone_sum _ c.I awayI,← Finset.mul_sum,e,mul_zero]
  · exact awayI i z

theorem cleared_each (m : Marks q k h w) (i : Row) :
    modCut c (lp q k w c.L) * modCut c (equation c i) = 0 := by
  cases i with
  | normalize =>
    have e := zero_tag c (.inr (.inl c.L))
    rw [trimmed,ite_eq_left rfl] at e
    rw [e,mul_zero]
  | conormal =>
    have ne : c.I ≠ c.L := by
      intro he
      have im := (gauge_sep c m).1
      rw [he] at im
      exact Finset.mem_compl.mp (gauge_sep c m).2 im
    have e := zero_tag c (.inr (.inl c.I))
    rw [trimmed,ite_eq_right ne,ite_eq_left rfl] at e
    rw [e,mul_zero]
  | time i => exact cleared_time c m i
  | freq j => rw [zero_freq c j,mul_zero]
  | annihilate i => rw [zero_ann c i,mul_zero]

/-- Ideal of polynomials killed modulo the cut by the distinguished left cofactor. -/
@[expose] def covered : Ideal Poly where
  carrier := {z | modCut c (lp q k w c.L) * modCut c z = 0}
  zero_mem' := by
    change modCut c (lp q k w c.L) * modCut c 0 = 0
    rw [map_zero,mul_zero]
  add_mem' := by
    intro x y hx hy
    change modCut c (lp q k w c.L) * modCut c x = 0 at hx
    change modCut c (lp q k w c.L) * modCut c y = 0 at hy
    change modCut c (lp q k w c.L) * modCut c (x+y) = 0
    rw [map_add,mul_add,hx,hy,add_zero]
  smul_mem' := by
    intro d x hx
    change modCut c (lp q k w c.L) * modCut c x = 0 at hx
    change modCut c (lp q k w c.L) * modCut c (d*x) = 0
    rw [map_mul,mul_left_comm,hx,mul_zero]

theorem clear_raw (m : Marks q k h w) (f : Poly) (hf : f ∈ relationIdeal c) :
    lp q k w c.L*f ∈ cut c := by
  have sub : relationIdeal c ≤ covered c := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact cleared_each c m i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change modCut c (lp q k w c.L*f) = 0
  rw [map_mul]
  exact sub hf

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
