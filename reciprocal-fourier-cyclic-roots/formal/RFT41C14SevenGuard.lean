module

public import RFT41C14SevenBlend

public section

/- The two period products at distinct target keys lead to a second and a third centered moment.
No list of triples or multiplication table of periods is used. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five

variable {ψ : ℂ} {Y : Finset I} {a b y z c : I}

/-- Power moment of the subset about the specified centre. -/
@[expose] def moment (Y : Finset I) (c : I) (d : ℕ) := ∑ x ∈ Y, (x-c)^d

private theorem m0 (y3 : Y.card=3) (c : I) : moment Y c 0=3 := by
  simp [moment,y3]
private theorem m1 (y3 : Y.card=3) (e : total Y=3*c) : moment Y c 1=0 := by
  simp only [moment,pow_one,Finset.sum_sub_distrib,Finset.sum_const,y3,nsmul_eq_mul]
  change total Y-((3:ℕ):I)*c=0
  simpa using sub_eq_zero.mpr e

private theorem factor (Y : Finset I) (c : I) (p q : ℕ) (t : I) :
    (∑ x ∈ Y, ∑ u ∈ Y, (x-c)^p*(u-c)^q*t) =
      moment Y c p * moment Y c q * t := by
  calc
    _ = ∑ x ∈ Y, (x-c)^p*(∑ u ∈ Y, (u-c)^q)*t := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.mul_sum,Finset.sum_mul]
    _ = _ := by rw [← Finset.sum_mul,← Finset.sum_mul]; rfl

theorem second_expansion (y3 : Y.card=3) (e : total Y=3*c) (r s : I) :
    blend (fun t : I => t^2) Y c r s=3*moment Y c 2*(r^2+s^2) := by
  calc
    _ = ∑ x ∈ Y, ∑ u ∈ Y, ((x-c)^2*(u-c)^0*r^2 +
          (x-c)^1*(u-c)^1*(2*r*s) + (x-c)^0*(u-c)^2*s^2) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,factor,m0 y3,m1 y3 e]
      ring

theorem third_expansion (y3 : Y.card=3) (e : total Y=3*c) (r s : I) :
    blend (fun t : I => t^3) Y c r s=3*moment Y c 3*(r^3+s^3) := by
  calc
    _ = ∑ x ∈ Y, ∑ u ∈ Y, ((x-c)^3*(u-c)^0*r^3 +
          (x-c)^2*(u-c)^1*(3*r^2*s) + (x-c)^1*(u-c)^2*(3*r*s^2) +
          (x-c)^0*(u-c)^3*s^3) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,factor,m0 y3,m1 y3 e]
      ring

private theorem free_of_second (y3 : Y.card=3) (e : total Y=3*c)
    (zero : moment Y c 2=0) : c ∉ Y := by
  intro mem
  obtain ⟨u,v,hu,hv,uv,T⟩ := mark_slots y3 mem
  have sum := (mark_total hu hv uv T).mp e
  have no : c ∉ ({c+u,c+v} : Finset I) := by
    have a : c≠c+u := fun h => hu (by linear_combination -h)
    have b : c≠c+v := fun h => hv (by linear_combination -h)
    simp [a,b]
  have sep : c+u ∉ ({c+v}:Finset I) := by simp [uv]
  rw [moment,T,Finset.sum_insert no,Finset.sum_insert sep,Finset.sum_singleton] at zero
  apply (mul_ne_zero (by decide : (2:I)≠0) (pow_ne_zero 2 hu))
  linear_combination zero + (u-v)*sum

theorem product_guard (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    (ab : a≠b) (yz : y≠z)
    (eq : Q ψ Y (y-a)*Q ψ Y (z-b)=Q ψ Y (y-b)*Q ψ Y (z-a)) :
    Free Y ∧ y+z=a+b := by
  let c := mean Y
  have center : total Y=3*c := (mean_iff Y _).mpr rfl
  have words := (same_sum hp Y c (show (y-a)+(z-b)=(y-b)+(z-a) by ring)).mp eq
  have s := compare_blend hp words (fun t : I => t^2)
  rw [second_expansion y3 center,second_expansion y3 center] at s
  have zero : moment Y c 2=0 := by
    apply mul_left_cancel₀ (mul_ne_zero
      (mul_ne_zero (by decide : (6:I)≠0) (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr yz))
    linear_combination -s
  have absent := free_of_second y3 center zero
  have nz : moment Y c 3≠0 := by
    simpa only [part,mul_one,moment] using third_live y3 absent center
  have t := compare_blend hp words (fun x : I => x^3)
  rw [third_expansion y3 center,third_expansion y3 center] at t
  refine ⟨⟨y3,absent⟩,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by decide : (9:I)≠0) (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr yz)) nz)
  linear_combination -t

end RF.T41.Fourteen.Rows.Seven
