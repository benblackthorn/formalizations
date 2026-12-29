module

public import RFT41C14SixZeroZero

public section

/- One shared input is two independent original slots. Eliminating their split leaves *one*
common phase coefficient on N. -/
open RF.T41.Fourteen.Rows.Four renaming wave_ne → wave_live

noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I} {h : I}

/-- The corrected transform is a constant multiple of one wave on the chosen frequencies. -/
@[expose] def Steady (ψ : ℂ) (P Y N : Finset I) (h : I) (F : I → ℂ) : Prop :=
  ∃ c : ℂ, ∀ t ∈ N, shot ψ P Y F t = c * wave ψ (h*t)

theorem at_joint (both : X ∩ Y = {h}) : h ∈ X ∧ h ∈ Y :=
  Finset.mem_inter.mp (show h ∈ X ∩ Y by rw [both]; simp)

theorem at_only (both : X ∩ Y = {h}) {x : I} (hx : x ∈ X) (hy : x ∈ Y) :
    x=h :=
  Finset.mem_singleton.mp (show x ∈ ({h} : Finset I) by
    rw [← both]
    exact Finset.mem_inter.mpr ⟨hx,hy⟩)

theorem hinge (ψ : ℂ) (both : X ∩ Y = {h}) (f g : I → ℂ) (t : I) :
    shot ψ (X ∪ Y) Y (merge X Y f g) t =
      (rowSum ψ X f t - rowSum ψ Y g t) + (-2*f h)*wave ψ (h*t) := by
  obtain ⟨hx,hy⟩ := at_joint both
  have a : rowSum ψ Y (pad X f) t = f h * wave ψ (h*t) := by
    unfold rowSum
    rw [Finset.sum_eq_single h]
    · simp [pad,RF.T41.Fourteen.Rows.Four.fill,hx]
    · intro x xy ne
      have no : x ∉ X := fun xx => ne (at_only both xx xy)
      simp [pad,RF.T41.Fourteen.Rows.Four.fill,no]
    · exact fun no => (no hy).elim
  have b : rowSum ψ Y (merge X Y f g) t =
      rowSum ψ Y (pad X f) t + rowSum ψ Y (pad Y g) t := by
    simp only [merge,rowSum,add_mul,Finset.sum_add_distrib]
  rw [shot,merged_sum,b,a,sum_pad ψ g (show Y ⊆ Y from fun _ a => a)]
  ring

theorem row_agree {F G : I → ℂ} (eq : ∀ x ∈ P, F x = G x) (ψ : ℂ) (t : I) :
    rowSum ψ P F t = rowSum ψ P G t := by
  unfold rowSum
  exact Finset.sum_congr rfl (fun x hx => by rw [eq x hx])

theorem shared_witness (hp : IsPrimitiveRoot ψ 7)
    (both : X ∩ Y = {h}) (anyN : N.Nonempty) (sol : Signed ψ X Y M N) :
    ∃ F : I → ℂ, (∃ x ∈ X ∪ Y, F x ≠ 0) ∧
      (∀ t ∈ M, rowSum ψ (X ∪ Y) F t = 0) ∧ Steady ψ (X ∪ Y) Y N h F := by
  obtain ⟨f,g,nz,pos,neg⟩ := sol
  let F := merge X Y f g
  have score (t : I) (ht : t ∈ N) :
      shot ψ (X ∪ Y) Y F t = (-2*f h)*wave ψ (h*t) := by
    unfold F
    rw [hinge ψ both,neg t ht,zero_add]
  refine ⟨F,?_,fun t ht => (merged_sum ψ X Y f g t).trans (pos t ht),
    -2*f h,score⟩
  by_contra! van
  obtain ⟨t,ht⟩ := anyN
  have off (x : I) (a : x ∈ Y) := van x (Finset.mem_union.mpr (.inr a))
  have z := score t ht
  rw [shot,zero_sum ψ van,zero_sum ψ off,mul_zero,sub_zero] at z
  have fh : f h = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right (wave_live hp _))).resolve_left
      (by norm_num)
  have fs (x : I) (xx : x ∈ X) : f x = 0 := by
    by_cases xy : x ∈ Y
    · rw [at_only both xx xy,fh]
    · simpa [F,merge,pad,RF.T41.Fourteen.Rows.Four.fill,xx,
        xy] using van x (Finset.mem_union.mpr (.inl xx))
  rcases nz with ⟨x,xx,ne⟩ | ⟨x,xy,ne⟩
  · exact ne (fs x xx)
  · apply ne
    by_cases xx : x ∈ X
    · simpa [F,merge,pad,RF.T41.Fourteen.Rows.Four.fill,xx,xy,fs x xx] using off x xy
    · simpa [F,merge,pad,RF.T41.Fourteen.Rows.Four.fill,xx,xy] using off x xy

theorem shared_rebuild (both : X ∩ Y = {h}) {F : I → ℂ}
    (live : ∃ x ∈ X ∪ Y, F x ≠ 0)
    (long : ∀ t ∈ M, rowSum ψ (X ∪ Y) F t = 0)
    (step : Steady ψ (X ∪ Y) Y N h F) : Signed ψ X Y M N := by
  obtain ⟨c,hc⟩ := step
  let f := fun x => if x=h then -c/2 else F x
  let g := fun x => if x=h then F x+c/2 else F x
  have eq (x : I) (hx : x ∈ X ∪ Y) : merge X Y f g x = F x := by
    by_cases xh : x=h
    · subst x
      obtain ⟨xx,xy⟩ := at_joint both
      simp only [merge,pad,RF.T41.Fourteen.Rows.Four.fill,f,g,ite_eq_left xx,ite_eq_left xy,
          ite_true]
      ring
    rcases Finset.mem_union.mp hx with xx|xy
    · have no : x ∉ Y := fun a => xh (at_only both xx a)
      simp [merge,pad,RF.T41.Fourteen.Rows.Four.fill,f,xx,no,xh]
    · have no : x ∉ X := fun a => xh (at_only both a xy)
      simp [merge,pad,RF.T41.Fourteen.Rows.Four.fill,g,xy,no,xh]
  have sm := row_agree eq ψ
  have sy := row_agree (P := Y)
    (fun x hx => eq x (Finset.mem_union.mpr (.inr hx))) ψ
  obtain ⟨x,hx,ne⟩ := live
  refine ⟨f,g,merge_live (x := x) (by rw [eq x hx]; exact ne),?_,?_⟩
  · intro t ht
    rw [← merged_sum,sm,long t ht]
  · intro t ht
    have z := hinge ψ both f g t
    have e : f h= -c/2 := ite_eq_left rfl
    rw [shot,sm,sy,← shot,e,hc t ht] at z
    linear_combination -z

end RF.T41.Fourteen.Rows.Six
