module

public import RFT41C14SixReflect
public import RFT41C14FiveSquare

public section

/- Keep a common original row when one is present. If there is no such row, the two distinct
short markers cannot both meet the width-five centroid condition. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q : ℂ} {X Y M N : Finset I}

theorem keep_two (X : Finset I) (y3 : Y.card=3) :
    ∃ T ⊆ Y, T.card=2 ∧ ((X ∩ Y).Nonempty → (X ∩ T).Nonempty) := by
  have first : ∃ h ∈ Y, (X ∩ Y).Nonempty → h ∈ X := by
    by_cases yes : (X ∩ Y).Nonempty
    · obtain ⟨h,hh⟩ := yes
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hh
      exact ⟨h,hy,fun _ => hx⟩
    · obtain ⟨h,hh⟩ := Finset.card_pos.mp (show 0 < Y.card by rw [y3]; norm_num)
      exact ⟨h,hh,fun e => (yes e).elim⟩
  obtain ⟨h,hy,sel⟩ := first
  have size : (Y.erase h).card=2 := by rw [Finset.card_erase_of_mem hy,y3]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (Y.erase h).card by rw [size]; norm_num)
  obtain ⟨zh,zy⟩ := Finset.mem_erase.mp hz
  refine ⟨Y.erase z,fun _ a => (Finset.mem_erase.mp a).2,?_,?_⟩
  · rw [Finset.card_erase_of_mem zy,y3]
  · intro yes
    exact ⟨h,Finset.mem_inter.mpr ⟨sel yes,Finset.mem_erase.mpr ⟨zh.symm,hy⟩⟩⟩

theorem five_by_six (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y2 : Y.card=2) (m4 : M.card=4) (n2 : N.card=2) :
    ¬ Signed (-q) X Y M N := by
  intro sol
  by_cases sep : Disjoint X Y
  · have far (t : I) (ht : t ∈ N) : Five.Far M {t} := by
      have sing : Signed (-q) X Y M {t} := by
        obtain ⟨f,g,live,pos,neg⟩ := sol
        refine ⟨f,g,live,pos,?_⟩
        intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact neg t ht
      exact ((Five.square_iff hq x3 y2 m4 (Finset.card_singleton t) sep).mp sing).2
    obtain ⟨i,j,ij,pair⟩ := Finset.card_eq_two.mp n2
    have ei := ((Five.far_at M i).mp (far i (by simp [pair]))).2.2
    have ej := ((Five.far_at M j).mp (far j (by simp [pair]))).2.2
    exact ij (mul_left_cancel₀ (show (3:I) ≠ 0 by decide) (ei.symm.trans ej))
  · have pos : (X ∩ Y).card ≠ 0 :=
      fun z => sep (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp z))
    have total := Finset.card_union_add_card_inter X Y
    have room : (X ∪ Y).card ≤ M.card := by omega
    have size := (row_cut hq room).mp sol
    have sub : X ∩ Y ⊆ Y := fun _ a => (Finset.mem_inter.mp a).2
    have bound := Finset.card_le_card sub
    omega

theorem glue_right {T : Finset I} (inc : T ⊆ Y) (r : Bool) (X : Finset I) :
    glue r X T ⊆ glue r X Y := by
  intro z hz
  rw [glue,Finset.mem_filter] at hz ⊢
  refine ⟨hz.1,?_⟩
  have keyIn := hz.2
  by_cases bitEq : bit z = r
  · rw [ite_eq_left bitEq] at keyIn ⊢
    exact keyIn
  · rw [ite_eq_right bitEq] at keyIn ⊢
    exact inc keyIn

theorem row_inclusion (q : ℂ) {U W : Side} (V : Side) (sub : W ⊆ U) :
    actual q (W,V) ≤ actual q (U,V) := by
  let put : ↥W → ↥U := fun x => ⟨x.val,sub x.property⟩
  have mat : physical q W V = (physical q U V).submatrix put id := rfl
  change (physical q W V).rank ≤ (physical q U V).rank
  rw [mat]
  exact Matrix.rank_submatrix_le _ put id

theorem retained_five (hq : IsPrimitiveRoot q 14) {U V : Side} (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2) :
    ∃ W : Side, W ⊆ U ∧ W.card=5 ∧
      ((keys U r ∩ keys U (!r)).Nonempty →
       (keys W r ∩ keys W (!r)).Nonempty) ∧ W.card ≤ actual q (W,V) := by
  obtain ⟨T,inc,t2,kept⟩ := keep_two (keys U r) y3
  let W := glue r (keys U r) T
  have sub : W ⊆ U := by
    have z := glue_right inc r (keys U r)
    rw [glue_back] at z
    exact z
  refine ⟨W,sub,?_,?_,?_⟩
  · unfold W
    rw [glue_sum,x3,t2]
  · unfold W
    rw [glue_bit,glue_other]
    exact kept
  · apply le_of_not_gt
    rw [oriented hq r e]
    unfold W
    rw [glue_bit,glue_other]
    exact five_by_six hq x3 t2 m4 n2

theorem lower33 (hq : IsPrimitiveRoot q 14) {U V : Side} (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2) :
    5 ≤ actual q (U,V) := by
  obtain ⟨W,sub,size,_,low⟩ := retained_five hq r e x3 y3 m4 n2
  rw [size] at low
  exact low.trans (row_inclusion q V sub)

end RF.T41.Fourteen.Rows.Six
