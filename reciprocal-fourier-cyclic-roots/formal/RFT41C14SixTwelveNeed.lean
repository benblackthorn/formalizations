module

public import RFT41C14SixTwelveMixed

public section

/- Grades four and five at the primitive price imply the pair guard and centering of the three
omitted target keys. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {ψ : ℂ} {X Y M N : Finset I} {h a b c d x y i j k : I}

/-- Monic cubic with prescribed roots zero and the two hole offsets. -/
@[expose] def rootPoly12 (a b x : I) := x*(x-a)*(x-b)

theorem Wing12.root_ne (w : Wing12 Y h x y) (v : Void12 (X ∪ Y) h a b) :
    rootPoly12 a b x≠0 := by
  have mem : h+x ∈ X ∪ Y := Finset.mem_union.mpr (.inr
    ((w.mem x).mpr (.inr (.inl rfl))))
  have xa : x≠a := fun e => (v.mem x).mpr (.inl e) mem
  have xb : x≠b := fun e => (v.mem x).mpr (.inr e) mem
  exact mul_ne_zero (mul_ne_zero w.nx (sub_ne_zero.mpr xa)) (sub_ne_zero.mpr xb)

theorem Omit12.live (u : Omit12 M c i j k) : Five.vand i j k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr u.ij.symm) (sub_ne_zero.mpr u.ik.symm))
    (sub_ne_zero.mpr u.jk.symm)

theorem pair_guard12 (hp : IsPrimitiveRoot ψ 7)
    (nd : d≠0) (ab : a≠b) (live : Five.vand i j k ≠ 0)
    (zero : response12 ψ a b x i j k d + response12 ψ a b y i j k d=0) :
    rootPoly12 a b x + rootPoly12 a b y=0 := by
  have e := test12 hp zero 4
  rw [alt_four,alt_four] at e
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (show (24:I)≠0 by decide) nd) (sub_ne_zero.mpr ab.symm)) live)
  rw [mul_zero]
  unfold rootPoly12
  simp only [Five.vand] at e ⊢
  linear_combination e

theorem center_guard12 (hp : IsPrimitiveRoot ψ 7)
    (w : Wing12 Y h x y) (r : Axis12 M N c d) (v : Void12 (X ∪ Y) h a b)
    (u : Omit12 M c i j k)
    (zero : response12 ψ a b x i j k d + response12 ψ a b y i j k d=0) :
    i+j+k=0 := by
  have pair := pair_guard12 hp r.nd v.ab u.live zero
  have e := test12 hp zero 5
  rw [alt_five,alt_five] at e
  have nz := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (show (40:I)≠0 by decide) r.nd) (sub_ne_zero.mpr v.ab.symm)) u.live
  have van : (rootPoly12 a b x*(a+b+x)+rootPoly12 a b y*(a+b+y))*(i+j+k)=0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    unfold rootPoly12
    simp only [Five.vand] at e ⊢
    linear_combination e
  have eq : rootPoly12 a b x*(a+b+x)+rootPoly12 a b y*(a+b+y) =
      rootPoly12 a b x * (x-y) := by linear_combination (a+b+y)*pair
  rw [eq] at van
  exact (mul_eq_zero.mp van).resolve_left
    (mul_ne_zero (w.root_ne v) (sub_ne_zero.mpr w.xy))

theorem centered_contains12 {T : Finset I} (size : T.card=3) (sum : (∑ t ∈ T,t)=3*c)
    (nd : d≠0) (np : c+d ∉ T) (nm : c-d ∉ T) : c ∈ T := by
  by_contra out
  obtain ⟨z,_,cub⟩ := cube_fibre size out sum
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<T.card by rw [size]; norm_num)
  have nx : x-c≠0 := sub_ne_zero.mpr (fun e => out (e ▸ hx))
  have ex : (x-c)^6=1 := ZMod.pow_card_sub_one_eq_one nx
  have ed : d^6=1 := ZMod.pow_card_sub_one_eq_one nd
  have eq : (d^3-(x-c)^3)*(d^3+(x-c)^3)=0 := by linear_combination ed-ex
  have xz := (cub x).mp hx
  rcases mul_eq_zero.mp eq with a|a
  · apply np
    apply (cub _).mpr
    rw [show c+d-c=d by ring]
    linear_combination a+xz
  · apply nm
    apply (cub _).mpr
    rw [show c-d-c= -d by ring]
    linear_combination xz-a

theorem center_omit12 (m4 : M.card=4) (r : Axis12 M N c d)
    (u : Omit12 M c i j k) (sum : i+j+k=0) :
    ∃ l : I, l≠0 ∧ Omit12 M c 0 l (-l) := by
  have size : (Mᶜ).card=3 := by
    rw [Finset.card_compl,m4]
    change Fintype.card (ZMod 7)-4=3
    rw [ZMod.card]
  have mean : (∑ t ∈ Mᶜ,t)=3*c := by
    rw [triple_sum u.missing (fun e => u.ij (by linear_combination -e))
      (fun e => u.ik (by linear_combination -e)) (fun e => u.jk (by linear_combination -e))]
    linear_combination -sum
  have plus : c+d ∈ M := r.inside (by rw [r.pair]; simp)
  have minus : c-d ∈ M := r.inside (by rw [r.pair]; simp)
  have mem := centered_contains12 size mean r.nd
    (fun e => Finset.mem_compl.mp e plus) (fun e => Finset.mem_compl.mp e minus)
  obtain ⟨z,l,w⟩ := wing_exists size mem
  have zl : z= -l := by linear_combination mean - w.total
  refine ⟨l,w.ny,?_,w.ny.symm,?_,?_⟩
  · rw [w.keys_eq,zl,show c-0=c by ring,show c-l=c+ -l by ring,
      show c- -l=c+l by ring]
  · intro e
    exact w.ny (by linear_combination e)
  · intro e
    apply mul_ne_zero (show (2:I)≠0 by decide) w.ny
    linear_combination e

end RF.T41.Fourteen.Rows.Six
