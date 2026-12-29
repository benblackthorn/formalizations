module

public import RFT41C14SixZeroTwo

public section

/- Relative offsets are notation in the original field of keys; both stars of the shared input
remain distinct. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {X Y P M N : Finset I} {h a b c d x y i j k : I}

/-- Three positions specified by a centre and two distinct nonzero offsets. -/
structure Wing12 (Y : Finset I) (h x y : I) : Prop where
  keys_eq : Y={h,h+x,h+y}
  nx : x≠0
  ny : y≠0
  xy : x≠y

/-- Pair inside the larger set with opposite nonzero offsets from the centre. -/
structure Axis12 (M N : Finset I) (c d : I) : Prop where
  pair : N={c+d,c-d}
  nd : d≠0
  inside : N ⊆ M

/-- Two missing positions with distinct prescribed offsets. -/
structure Void12 (P : Finset I) (h a b : I) : Prop where
  holes : Pᶜ={h+a,h+b}
  ab : a≠b

/-- Three missing frequencies with distinct offsets subtracted from the centre. -/
structure Omit12 (M : Finset I) (c i j k : I) : Prop where
  missing : Mᶜ={c-i,c-j,c-k}
  ij : i≠j
  ik : i≠k
  jk : j≠k

theorem Wing12.mem (w : Wing12 Y h x y) (t : I) :
    h+t ∈ Y ↔ t=0 ∨ t=x ∨ t=y := by
  rw [w.keys_eq]
  simp

theorem Wing12.total (w : Wing12 Y h x y) :
    (∑ z ∈ Y,z)=3*h+(x+y) := by
  have hx : h≠h+x := by intro e; exact w.nx (by linear_combination -e)
  have hy : h≠h+y := by intro e; exact w.ny (by linear_combination -e)
  rw [triple_sum w.keys_eq hx hy (fun e => w.xy (add_left_cancel e))]
  ring

theorem Void12.mem (v : Void12 P h a b) (t : I) :
    h+t ∉ P ↔ t=a ∨ t=b := by
  rw [← Finset.mem_compl,v.holes]
  simp

theorem Omit12.frame (u : Omit12 M c i j k) (v : Void12 P h a b) :
    Five.Frame P M (h+a) (h+b) (c-i) (c-j) (c-k) :=
  ⟨fun e => v.ab (add_left_cancel e),fun e => u.ij (by linear_combination -e),
    fun e => u.ik (by linear_combination -e),fun e => u.jk (by linear_combination -e),
    v.holes,u.missing⟩

theorem wing_exists (y3 : Y.card=3) (hy : h ∈ Y) :
    ∃ x y, Wing12 Y h x y := by
  have two : (Y.erase h).card=2 := by rw [Finset.card_erase_of_mem hy,y3]
  obtain ⟨u,v,uv,pair⟩ := Finset.card_eq_two.mp two
  have uh := (Finset.mem_erase.mp (show u ∈ Y.erase h by rw [pair]; simp)).1
  have vh := (Finset.mem_erase.mp (show v ∈ Y.erase h by rw [pair]; simp)).1
  refine ⟨u-h,v-h,?_,sub_ne_zero.mpr uh,sub_ne_zero.mpr vh,
    fun e => uv (by linear_combination e)⟩
  rw [show h+(u-h)=u by ring,show h+(v-h)=v by ring,← pair,Finset.insert_erase hy]

theorem axis_exists (n2 : N.card=2) (v2 : (M ∩ N).card=2) :
    ∃ c d, Axis12 M N c d := by
  obtain ⟨n,p,np,pair⟩ := Finset.card_eq_two.mp n2
  obtain ⟨c,d,nn,pp⟩ := half_keys n p
  refine ⟨c,d,by rw [pair,nn,pp],?_,double_target n2 v2⟩
  intro e
  apply np
  linear_combination nn - pp + 2*e

theorem relative_frame (p5 : P.card=5) (m4 : M.card=4) (h c : I) :
    ∃ a b i j k, Void12 P h a b ∧ Omit12 M c i j k := by
  obtain ⟨A,B,u,v,w,fr⟩ := Five.get_frame p5 m4
  refine ⟨A-h,B-h,c-u,c-v,c-w,⟨?_,fun e => fr.ab (by linear_combination e)⟩,
    ?_,fun e => fr.ij (by linear_combination -e),
    fun e => fr.ik (by linear_combination -e),fun e => fr.jk (by linear_combination -e)⟩
  · rw [show h+(A-h)=A by ring,show h+(B-h)=B by ring,fr.holes]
  · rw [show c-(c-u)=u by ring,show c-(c-v)=v by ring,show c-(c-w)=w by ring,
      fr.missing]

end RF.T41.Fourteen.Rows.Six
