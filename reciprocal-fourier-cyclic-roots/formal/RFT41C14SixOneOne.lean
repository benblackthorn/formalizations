module

public import RFT41C14SixLever

public section

/- A sole missing short target cannot coexist with a retained marker when the input layers meet
once. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I} {h a b i j k : I}

theorem single_union (six : X.card + Y.card = 6)
    (one : (X ∩ Y).card = 1) : (X ∪ Y).card=5 := by
  have e := (Finset.card_union_add_card_inter X Y).trans six
  rw [one] at e
  exact Nat.succ.inj e

theorem mixed_impossible (hp : IsPrimitiveRoot ψ 7)
    (fr : Five.Frame P M a b i j k) (w : I)
    (step : Steady ψ P Y N h (Five.gen ψ a b w i j k))
    {s t : I} (ns : s ∈ N) (nt : t ∈ N) (ms : s ∉ M) (mt : t ∈ M) :
    False := by
  let F := Five.gen ψ a b w i j k
  have z : marked ψ P h F t = 0 := by
    unfold marked F
    rw [Five.long_zero hp fr w t mt,zero_mul]
  have e : marked ψ P h F s - marked ψ P h F t =
      2*(marked ψ Y h F s - marked ψ Y h F t) := steady_pair hp step ns nt
  rw [z,sub_zero] at e
  have ord := mark_order hp Y h (Five.gen_integral hp a b w i j k)
  apply Five.spectral_odd hp fr w ms
  refine ⟨(marked ψ Y h F s - marked ψ Y h F t) * wave ψ (h*s),
    (order_sub hp (ord s) (ord t)).mul (power_order ψ _) hp,?_⟩
  have inv : wave ψ (-(h*s))*wave ψ (h*s)=1 := by rw [mul_comm,wave_cancel hp]
  calc
    rowSum ψ P F s = marked ψ P h F s * wave ψ (h*s) := by
      rw [marked,mul_assoc,inv,mul_one]
    _ = _ := by rw [e,mul_assoc]

theorem one_one (hq : IsPrimitiveRoot q 14) (six : X.card + Y.card=6)
    (u1 : (X ∩ Y).card=1) (m4 : M.card=4) (n2 : N.card=2)
    (v1 : (M ∩ N).card=1) : ¬ Signed (-q) X Y M N := by
  intro sol
  have p5 := single_union six u1
  obtain ⟨h,both⟩ := Finset.card_eq_one.mp u1
  obtain ⟨a,b,i,j,k,fr⟩ := Five.get_frame p5 m4
  obtain ⟨t,e⟩ := Finset.card_eq_one.mp v1
  obtain ⟨mt,nt⟩ := at_joint e
  have outside : ∃ s ∈ N, s ∉ M := by
    by_contra! inside
    have sub : N ⊆ M ∩ N :=
      fun x hx => Finset.mem_inter.mpr ⟨inside x hx,hx⟩
    have bad := Finset.card_le_card sub
    rw [n2,v1] at bad
    norm_num at bad
  obtain ⟨s,ns,ms⟩ := outside
  have dim : (X ∪ Y).card=M.card+1 := by rw [p5,m4]
  have step := (lever_frame hq both (N := N) ⟨t,nt⟩ dim fr k).mp sol
  exact mixed_impossible (seven_root hq) fr k step ns nt ms mt

theorem literal11 (hq : IsPrimitiveRoot q 14) {U V : Side} (r e : Bool)
    (six : (keys U r).card + (keys U (!r)).card = 6)
    (u1 : (keys U r ∩ keys U (!r)).card = 1)
    (m4 : (keys V e).card = 4) (n2 : (keys V (!e)).card = 2)
    (v1 : (keys V e ∩ keys V (!e)).card = 1) :
    ¬ actual q (U,V) < U.card := by
  rw [oriented hq r e]
  exact one_one hq six u1 m4 n2 v1

end RF.T41.Fourteen.Rows.Six
