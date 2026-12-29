module

public import Order25GapPairMeet
import Order25GapPairMarks
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- One coordinate per mixed color, complete in both directions on
   the same labelled intersection. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Flat

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Recover the row in fibre 4 associated to the component. -/
def point : Color → F
  | .inl a => a.val
  | .inr _ => 1

/-- Choose derivative one except in the second class at row one, where it is two. -/
def rep : Color → F
  | .inl _ => 1
  | .inr yes => if yes then 1 else 2

theorem rep_nz (c : Color) : rep c ≠ 0 := by
  rcases c with a|b
  · exact one_ne_zero
  · cases b <;> decide

theorem point_paint (c : Color) : paint (point c) (rep c) = c := by
  rcases c with a|b
  · simp [point,paint,a.property]
  · cases b <;> decide

/-- Sample the mixed component at its chosen site in fibre 4. -/
def extraRead (x : Modes) (j : Extra) : ℂ :=
  tip x j.1.val (point j.2) (rep j.2)

theorem read_extra (f : Pure → ℂ) (v : Extra → ℂ) :
    extraRead (assemble f (spread v)) = v := by
  funext j
  rcases j with ⟨p,b⟩
  let r : NZ := ⟨p.val*rep b,mul_ne_zero p.property (rep_nz b)⟩
  have slope : r.val/p.val = rep b := by
    apply (div_eq_iff p.property).mpr
    exact mul_comm _ _
  have tag0 : tag (point b) 4 p r = (p,b) := by
    unfold tag pigment
    rw [slope,sub_self,zero_mul,add_zero,point_paint]
  change mixedRead (assemble f (spread v)) (point b) 4 p r = v (p,b)
  rw [read_mixed]
  exact congrArg v tag0

theorem sample_tip {x : Modes} (h : x ∈ allClocks false)
    (p : NZ) (a e : F) (he : e ≠ 0) :
    tip x p.val a e = extraRead x (p,paint a e) := by
  by_cases ha : a=1
  · subst a
    change tip x p.val 1 e = tip x p.val (point (paint 1 e)) (rep (paint 1 e))
    have casesE : ∀ t : F, t ≠ 0 →
        t = rep (.inr (bit t)) ∨ -t = rep (.inr (bit t)) := by decide
    have one : paint 1 e = .inr (bit e) := by simp [paint]
    rw [one]
    change tip x p.val 1 e = tip x p.val 1 (rep (.inr (bit e)))
    rcases casesE e he with pos|neg
    · exact congrArg (tip x p.val 1) pos
    · exact (central_flip h p.property e).trans (congrArg (tip x p.val 1) neg)
  · have e0 : paint a e = .inl ⟨a,ha⟩ := by simp [paint,ha]
    rw [e0]
    change tip x p.val a e = tip x p.val a 1
    have first : tip x p.val a 1 = tip x p.val a 2 := by
      simpa only [mul_one] using away_double h p.property a 1 ha one_ne_zero
    have second : tip x p.val a 2 = tip x p.val a 4 := by
      exact (away_double h p.property a 2 ha (by decide)).trans
        (congrArg (tip x p.val a) (show (2:F)*2=4 by decide))
    have third : tip x p.val a 4 = tip x p.val a 3 := by
      exact (away_double h p.property a 4 ha (by decide)).trans
        (congrArg (tip x p.val a) (show (2:F)*4=3 by decide))
    rcases (show ∀ y : F, y ≠ 0 → y=1 ∨ y=2 ∨ y=4 ∨ y=3 by decide) e he with
      v|v|v|v
    · rw [v]
    · rw [v]; exact first.symm
    · rw [v]; exact (first.trans second).symm
    · rw [v]; exact ((first.trans second).trans third).symm

theorem sample_mix {x : Modes} (h : x ∈ allClocks false) :
    mixedRead x = spread (extraRead x) := by
  funext s k p r
  let c := r.val/p.val
  let a := s+(4-k)*c
  have hc : c ≠ 0 := div_ne_zero r.property p.property
  have cell : p.val*c = r.val := (mul_comm _ _).trans (div_mul_cancel₀ _ p.property)
  change x (s,k) (p.val,r.val) = extraRead x (p,paint a c)
  by_cases hk : k=4
  · have equal : a=s := by unfold a; rw [hk,sub_self,zero_mul,add_zero]
    rw [equal,hk,← cell]
    exact sample_tip h p s c hc
  · have read : x (s,k) (p.val,r.val) = ordinary x p.val a c k := by
      have back : a-(4-k)*c=s := by unfold a; ring
      unfold ordinary
      rw [back,cell]
    have ne := sub_ne_zero.mpr (Ne.symm hk)
    refine read.trans ((along h p.property a c k 0 hk (by decide)).trans ?_)
    rw [meet_tip h p.property a c (4-k) ne,
      sample_tip h p a _ (chord_nz a c _ hc ne),chord_paint a c _ ne]

/-- The zero-phase joint space has independent coordinates on 65 unmixed and 24 mixed components. -/
def flatSamples : ↥(allClocks false) ≃ₗ[ℂ] ((Pure → ℂ) × (Extra → ℂ)) where
  toFun x := (pureRead x.val,extraRead x.val)
  invFun fv := ⟨assemble fv.1 (spread fv.2),insert_flat fv.1 fv.2⟩
  left_inv x := by
    apply Subtype.ext
    change assemble (pureRead x.val) (spread (extraRead x.val)) = x.val
    rw [← sample_mix x.property]
    exact assemble_read ((every_edges false x.val).mp x.property 1 one_ne_zero)
  right_inv fv := Prod.ext (read_pure fv.1 (spread fv.2)) (read_extra fv.1 fv.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extra_size : Fintype.card Extra = 24 := by
  have away : Fintype.card Away = 4 := by decide
  have bits : Fintype.card Bool = 2 := by decide
  simp only [Extra,Color,Fintype.card_prod,Fintype.card_sum,nz_size,away,bits]

theorem flat_common : Module.finrank ℂ ↥(allClocks false) = 89 := by
  rw [flatSamples.finrank_eq,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    pure_size,extra_size]

theorem flat_full : fullDim (Rat.castHom ℂ) (board false 1) = 89 :=
  (scalar_descent false).2.trans flat_common

theorem flat_mark (a d : Axis) : markDim (Rat.castHom ℂ) (board false 1) a d = 40 := by
  have e : markDim (Rat.castHom ℂ) (board false 1) a d + 49 = 40 + 49 :=
    (restore_marks (Rat.castHom ℂ) false a d).symm.trans flat_full
  exact Nat.add_right_cancel e

end LegendrePairs.Order25.FifthCensus.GapPair.Flat
end
