module

public import Order25GapPairRigidArms

public section

/- Only the secondary zero slices are needed. The unique cubic key kills both
   possible first-coordinate offsets. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Strips (ray small upper_three)
variable {z w : Params} {R S : Equiv.Perm Axis} {f g : Axis → F}

theorem key_axis (e : Read (centered z) (centered w) R S f g) :
    ∃ β d : F, β ≠ 0 ∧ ∀ j : Axis, (S j).1=β*j.1+d := by
  obtain ⟨U,shift⟩ := transport (origin_col z) e
  obtain ⟨c,m⟩ := rows shift
  have n : c ≠ 0 := by
    intro h
    exact nonconstant S (fun j => by rw [m,h,zero_mul])
  refine ⟨c⁻¹,-(c⁻¹*(S.symm origin).1),inv_ne_zero n,?_⟩
  intro j
  have v := m (S j)
  rw [multiplier,S.symm_apply_apply] at v
  calc
    _ = c⁻¹*(c*(S j).1) := by rw [← mul_assoc,inv_mul_cancel₀ n,one_mul]
    _ = _ := by rw [← v]; ring

theorem colour_read (e : Read (centered z) (centered w) R S f g)
    {β d : F} (key : ∀ j : Axis, (S j).1=β*j.1+d) (v : F) :
    ∃ y b : F, y ≠ 0 ∧ ∀ u, ray v u = y*ray (β*v+d) (R (u,0)).1+b := by
  let y := (S (v,1)).2 - (S (v,0)).2
  let b := g (v,1)-g (v,0)
  have eq (u : F) : ray v u = y*ray (β*v+d) (R (u,0)).1+b := by
    calc
      _ = centered w (u,0) (v,1) - centered w (u,0) (v,0) := by
        simp only [centered]; ring
      _ = _ := by
        rw [e _ _,e _ _]
        simp only [centered,key,y,b]
        ring
  refine ⟨y,b,?_,eq⟩
  intro h
  have at₁ : ray v 1=1 := (show ∀ t : F, ray t 1=1 by decide) _
  have at₀ : ray v 0=0 := (show ∀ t : F, ray t 0=0 by decide) _
  have d₀ := eq 0
  have d₁ := eq 1
  rw [at₀,h,zero_mul,zero_add] at d₀
  rw [at₁,h,zero_mul,zero_add] at d₁
  exact one_ne_zero (d₁.trans d₀.symm)

theorem first_axis (e : Read (centered z) (centered w) R S f g)
    {β d : F} (n : β ≠ 0) (key : ∀ j : Axis, (S j).1=β*j.1+d) :
    ∃ α b : F, α ≠ 0 ∧ ∀ u : F, (R (u,0)).1 = α*u+b := by
  obtain ⟨v,live,hit⟩ := (show ∀ β d : F, β ≠ 0 → ∃ v : F, v ≠ 0 ∧ β*v+d ≠ 0
    by decide) β d n
  obtain ⟨y,c,nz,data⟩ := colour_read e key v
  refine ⟨y⁻¹,-(y⁻¹*c),inv_ne_zero nz,?_⟩
  intro u
  have h := data u
  simp only [ray,ite_eq_right live,ite_eq_right hit] at h
  have solve : y*(R (u,0)).1 = u-c := by
    calc
      _ = (y*(R (u,0)).1 + c) - c := by rw [add_sub_cancel_right]
      _ = u-c := congrArg (fun x => x-c) h.symm
  calc
    _ = y⁻¹*(y*(R (u,0)).1) := by rw [← mul_assoc,inv_mul_cancel₀ nz,one_mul]
    _ = _ := by rw [solve]; ring

theorem offsets {α b d y c : F} (ha : α ≠ 0) (hy : y ≠ 0)
    (h : ∀ u : F, u^3=y*ray d (α*u+b)+c) : d=0 ∧ b=0 := by
  let f₀ := fun u : F => u^3
  have literal := upper_three f₀ 0 0 0 1 0 (by intro x; unfold f₀; ring)
  have zd : d=0 := by
    by_contra n
    have jet := upper_three f₀ (y*b+c) (y*α) 0 0 0 (by
      intro x
      refine (h x).trans ?_
      rw [ray,ite_eq_right n]
      ring)
    exact one_ne_zero (literal.2.1.symm.trans jet.2.1)
  subst d
  have jet := upper_three f₀ (y*b^3+c) (3*y*α*b^2) (3*y*α^2*b) (y*α^3) 0 (by
    intro x
    refine (h x).trans ?_
    rw [ray,ite_eq_left rfl]
    ring)
  have killed : 3*y*α^2*b=0 := jet.1.symm.trans literal.1
  exact ⟨rfl,(mul_eq_zero.mp killed).resolve_left
    (mul_ne_zero (mul_ne_zero (by decide) hy) (pow_ne_zero _ ha))⟩

theorem axes (e : Read (centered z) (centered w) R S f g) :
    ∃ α β : F, α ≠ 0 ∧ β ≠ 0 ∧ (∀ u : F, (R (u,0)).1=α*u) ∧
      ∀ j : Axis, (S j).1=β*j.1 := by
  obtain ⟨β,d,n,key⟩ := key_axis e
  obtain ⟨α,b,na,line⟩ := first_axis e n key
  obtain ⟨y,c,ny,cube⟩ := colour_read e key 0
  have cut (u : F) : u^3 = y*ray d (α*u+b)+c := by
    have t := cube u
    rw [show ray 0 u = u^3 by simp [ray],mul_zero,zero_add,line] at t
    exact t
  obtain ⟨zd,zb⟩ := offsets na ny cut
  subst d; subst b
  exact ⟨α,β,na,n,fun u => (line u).trans (add_zero _),
    fun j => (key j).trans (add_zero _)⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
