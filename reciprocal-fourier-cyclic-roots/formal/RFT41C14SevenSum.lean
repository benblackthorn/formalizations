module

public import RFT41C14FiveCount

public section

/- A signed coefficient pair and the actual sum on all seven keys, retaining coefficients at
each doubly occupied key. The upper bound on overlaps is used only to ensure a nonzero sum. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open RF.T41.Fourteen.Rows.Five

variable {q ψ : ℂ} {X Y M N : Finset I}

/-- Full Fourier sum over all seven residues. -/
@[expose] def hat (ψ : ℂ) (F : I → ℂ) := rowSum ψ Finset.univ F
/-- Outside the first set the function agrees with the zero extension from the second. -/
@[expose] def matchOff (X Y : Finset I) (F g : I → ℂ) : Prop :=
  ∀ i, i ∉ X → F i=pad Y g i
/-- At the specified frequencies the full transform equals twice the partial sum. -/
@[expose] def matchShort (ψ : ℂ) (Y N : Finset I) (F g : I → ℂ) : Prop :=
  ∀ t ∈ N, hat ψ F t=2*rowSum ψ Y g t

theorem scale_sum (ψ c : ℂ) (T : Finset I) (F : I → ℂ) (t : I) :
    rowSum ψ T (fun i => c*F i) t=c*rowSum ψ T F t := by
  simp only [rowSum,Finset.mul_sum,mul_assoc]

theorem signed_sum_iff (hq : IsPrimitiveRoot q 14)
    (cap : (X ∩ Y).card ≤ N.card) :
    Signed (-q) X Y M N ↔ ∃ (F g : I → ℂ), (∃ i, F i≠0) ∧
      matchOff X Y F g ∧ (∀ t ∈ M, hat (-q) F t=0) ∧ matchShort (-q) Y N F g := by
  constructor
  · rintro ⟨f,g,nz,pos,neg⟩
    let F := fun i => pad X f i + pad Y g i
    have cost (t : I) :
        hat (-q) F t=rowSum (-q) X f t+rowSum (-q) Y g t := by
      rw [← sum_pad (-q) f (Finset.subset_univ X),
          ← sum_pad (-q) g (Finset.subset_univ Y)]
      simp only [F,hat,rowSum,add_mul,Finset.sum_add_distrib]
    have off : matchOff X Y F g := by intro i no; simp [F,pad,RF.T41.Fourteen.Rows.Four.fill,no]
    have short : matchShort (-q) Y N F g := by
      intro t ht
      rw [cost]
      linear_combination neg t ht
    refine ⟨F,g,?_,off,fun t ht => (cost t).trans (pos t ht),short⟩
    by_contra! z
    have vanish (i : I) (hi : i ∈ Y) (no : i ∉ X ∩ Y) : g i=0 := by
      have nx : i ∉ X := fun a => no (Finset.mem_inter.mpr ⟨a,hi⟩)
      simpa [F,pad,RF.T41.Fourteen.Rows.Four.fill,hi,nx] using z i
    have inc : X ∩ Y ⊆ Y := fun _ h => (Finset.mem_inter.mp h).2
    have null := prime_force hq cap g (by
      intro t ht
      rw [← trim (-q) g inc vanish]
      have a := short t ht
      have b : hat (-q) F t=0 := zero_sum (-q) (X:=Finset.univ) (f:=F) (fun i _ => z i) t
      exact (mul_eq_zero.mp (a.symm.trans b)).resolve_left (by norm_num))
    have gy (i : I) (hi : i ∈ Y) : g i=0 := by
      by_cases a : i ∈ X ∩ Y
      · exact null i a
      · exact vanish i hi a
    rcases nz with ⟨i,hi,nf⟩|⟨i,hi,ng⟩
    · apply nf
      by_cases a : i ∈ Y
      · simpa [F,pad,RF.T41.Fourteen.Rows.Four.fill,hi,a,gy i a] using z i
      · simpa [F,pad,RF.T41.Fourteen.Rows.Four.fill,hi,a] using z i
    · exact ng (gy i hi)
  · rintro ⟨F,g,⟨i,ni⟩,off,pos,neg⟩
    let f := fun j => F j-pad Y g j
    have van (j : I) (_ : j ∈ (Finset.univ : Finset I)) (no : j ∉ X) :
        f j=0 := sub_eq_zero.mpr (off j no)
    have cost (t : I) :
        rowSum (-q) X f t=hat (-q) F t-rowSum (-q) Y g t := by
      rw [← trim (-q) f (Finset.subset_univ X) van,← sum_pad (-q) g (Finset.subset_univ Y)]
      simp only [f,hat,rowSum,sub_mul,Finset.sum_sub_distrib]
    refine ⟨f,g,?_,?_,?_⟩
    · by_cases a : pad Y g i=0
      · have b : i ∈ X := by
          by_contra no
          exact ni ((off i no).trans a)
        exact Or.inl ⟨i,b,by simpa [f,a] using ni⟩
      · have y : i ∈ Y := by by_contra no; exact a (by simp [pad,RF.T41.Fourteen.Rows.Four.fill,no])
        exact Or.inr ⟨i,y,by simpa [pad,RF.T41.Fourteen.Rows.Four.fill,y] using a⟩
    · intro t ht
      rw [cost,pos t ht]
      ring
    · intro t ht
      rw [cost,neg t ht]
      ring

end RF.T41.Fourteen.Rows.Seven
