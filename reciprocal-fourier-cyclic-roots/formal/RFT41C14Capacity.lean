module

public import RFT41C14FourCount

public section

/- The two capacity tests are different implications. Each is an iff when its own literal
cardinality guard holds. Neither is an assertion that a relation has nullity one. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Capacity
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four

variable {q ψ : ℂ} {X Y M N T : Finset I}

/-- A nonzero combination on the selected support annihilates the indicated Fourier rows. -/
@[expose] def Simple (ψ : ℂ) (X M : Finset I) : Prop :=
  ∃ f : I → ℂ, (∃ i ∈ X, f i≠0) ∧ ∀ t ∈ M, rowSum ψ X f t=0

theorem simple_iff (hq : IsPrimitiveRoot q 14) (X M : Finset I) :
    Simple (-q) X M ↔ M.card < X.card := by
  constructor
  · rintro ⟨f,⟨i,hi,ne⟩,van⟩
    by_contra! room
    exact ne (prime_force hq room f van i hi)
  · intro lt
    let U := glue false X ∅
    let V := glue false M ∅
    have up : actual q (U,V) ≤ V.card := by
      simpa [actual] using Matrix.rank_le_card_width (physical q U V)
    have loss : actual q (U,V) < U.card := by
      apply lt_of_le_of_lt up
      simpa [U,V,glue_sum] using lt
    have a := (signed_iff hq U V false).mp loss
    unfold U V at a
    have empty : keys (glue false X ∅) true = ∅ := glue_other false X ∅
    rw [glue_bit,empty,glue_bit,glue_other] at a
    obtain ⟨f,g,nz,van,_⟩ := a
    refine ⟨f,nz.resolve_right (by simp),?_⟩
    intro t ht
    simpa [rowSum] using van t ht

/-- Restrict to the indicated sites and extend by zero. -/
@[expose] def pad := @RF.T41.Fourteen.Rows.Four.fill

theorem trim (ψ : ℂ) (f : I → ℂ) (inc : T ⊆ X)
    (off : ∀ i ∈ X, i ∉ T → f i=0) (t : I) :
    rowSum ψ X f t = rowSum ψ T f t := by
  symm
  exact Finset.sum_subset inc (by intro i hi no; rw [off i hi no,zero_mul])

theorem sum_pad (ψ : ℂ) (f : I → ℂ) (inc : T ⊆ X) (t : I) :
    rowSum ψ X (pad T f) t = rowSum ψ T f t := by
  rw [trim ψ (pad T f) inc (by intro i _ no; simp [pad,RF.T41.Fourteen.Rows.Four.fill,no])]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp [pad,RF.T41.Fourteen.Rows.Four.fill,hi]

theorem zero_sum (ψ : ℂ) {f : I → ℂ} (off : ∀ i ∈ X, f i=0) (t : I) :
    rowSum ψ X f t=0 :=
  Finset.sum_eq_zero (by intro i hi; rw [off i hi,zero_mul])

theorem reverse_sum (ψ : ℂ) (f : I → ℂ) (X : Finset I) (t : I) :
    rowSum ψ X (fun i => -f i) t = -rowSum ψ X f t := by
  simp only [rowSum,neg_mul,Finset.sum_neg_distrib]

/-- When the positive-frequency layer can see every occupied key,
A+B must cancel identically. The remaining relation is *exactly* the
ordinary one on X∩Y against N, in either direction. -/
theorem row_cut (hq : IsPrimitiveRoot q 14) (room : (X ∪ Y).card ≤ M.card) :
    Signed (-q) X Y M N ↔ N.card < (X ∩ Y).card := by
  rw [← simple_iff hq]
  constructor
  · rintro ⟨f,g,nz,pos,neg⟩
    let F := fun i => pad X f i + pad Y g i
    have incx : X ⊆ X ∪ Y := fun _ h => Finset.mem_union.mpr (.inl h)
    have incy : Y ⊆ X ∪ Y := fun _ h => Finset.mem_union.mpr (.inr h)
    have plus (t : I) :
        rowSum (-q) (X ∪ Y) F t = rowSum (-q) X f t + rowSum (-q) Y g t := by
      rw [← sum_pad (-q) f incx,← sum_pad (-q) g incy]
      simp only [F,rowSum,add_mul,Finset.sum_add_distrib]
    have null := prime_force hq room F (fun t ht => (plus t).trans (pos t ht))
    have off (i : I) (hi : i ∈ X) (out : i ∉ X ∩ Y) : f i=0 := by
      have no : i ∉ Y := fun a => out (Finset.mem_inter.mpr ⟨hi,a⟩)
      simpa [F,pad,RF.T41.Fourteen.Rows.Four.fill,hi,no] using null i (incx hi)
    refine ⟨f,?_,?_⟩
    · rcases nz with ⟨i,hi,ne⟩|⟨i,hi,ne⟩
      · exact ⟨i,by by_contra h; exact ne (off i hi h),ne⟩
      · have z := null i (incy hi)
        have h : i ∈ X := by
          by_contra no
          exact ne (by simpa [F,pad,RF.T41.Fourteen.Rows.Four.fill,no,hi] using z)
        refine ⟨i,Finset.mem_inter.mpr ⟨h,hi⟩,fun eq => ne ?_⟩
        simpa [F,pad,RF.T41.Fourteen.Rows.Four.fill,h,hi,eq] using z
    · intro t ht
      have inc : X ∩ Y ⊆ X := fun _ h => (Finset.mem_inter.mp h).1
      rw [← trim (-q) f inc off]
      have a := (plus t).symm.trans (zero_sum (-q) null t)
      apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
      linear_combination a + (neg t ht)
  · rintro ⟨f,⟨i,hi,ne⟩,van⟩
    have x : X ∩ Y ⊆ X := fun _ h => (Finset.mem_inter.mp h).1
    have y : X ∩ Y ⊆ Y := fun _ h => (Finset.mem_inter.mp h).2
    refine ⟨pad (X ∩ Y) f,fun i => -pad (X ∩ Y) f i,
      Or.inl ⟨i,x hi,by simpa [pad,RF.T41.Fourteen.Rows.Four.fill,hi] using ne⟩,?_,?_⟩
    · intro t _
      rw [reverse_sum,sum_pad (-q) f x,sum_pad (-q) f y,add_neg_cancel]
    · intro t ht
      rw [reverse_sum,sum_pad (-q) f x,sum_pad (-q) f y,van t ht]
      ring

/-- A different mechanism: enough doubled targets force all short
coefficients to vanish. The first layer then sees M∪N instead of M. -/
theorem column_cut (hq : IsPrimitiveRoot q 14) (room : Y.card ≤ (M ∩ N).card) :
    Signed (-q) X Y M N ↔ (M ∪ N).card < X.card := by
  rw [← simple_iff hq]
  constructor
  · rintro ⟨f,g,nz,pos,neg⟩
    have null := prime_force hq room g (by
      intro t ht
      obtain ⟨hm,hn⟩ := Finset.mem_inter.mp ht
      apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
      linear_combination (pos t hm) - (neg t hn))
    have bad : ¬ (∃ i ∈ Y, g i≠0) := by
      rintro ⟨i,hi,ne⟩
      exact ne (null i hi)
    refine ⟨f,nz.resolve_right bad,?_⟩
    intro t ht
    rcases Finset.mem_union.mp ht with a|a
    · simpa only [zero_sum (-q) null t,add_zero] using pos t a
    · simpa only [zero_sum (-q) null t,sub_zero] using neg t a
  · rintro ⟨f,nz,van⟩
    refine ⟨f,fun _ => 0,Or.inl nz,?_,?_⟩
    · intro t ht
      rw [van t (Finset.mem_union.mpr (.inl ht))]
      simp [rowSum]
    · intro t ht
      rw [van t (Finset.mem_union.mpr (.inr ht))]
      simp [rowSum]

theorem flip_rows (ψ : ℂ) (X Y M N : Finset I) :
    Signed ψ X Y M N → Signed ψ Y X M N := by
  rintro ⟨f,g,nz,pos,neg⟩
  refine ⟨g,f,nz.elim Or.inr Or.inl,?_,?_⟩
  · intro t ht
    rw [add_comm,pos t ht]
  · intro t ht
    linear_combination -(neg t ht)

/-- Original U,V, independent physical first bits r,e. -/
theorem oriented {U V : Side} (hq : IsPrimitiveRoot q 14) (r e : Bool) :
    actual q (U,V) < U.card ↔
      Signed (-q) (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) := by
  rw [signed_iff hq U V e]
  cases r
  · rfl
  · exact ⟨flip_rows _ _ _ _ _,flip_rows _ _ _ _ _⟩

end RF.T41.Fourteen.Rows.Capacity
