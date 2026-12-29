module

public import RFT41C14SixCapacity

public section

/- The only disjoint 5+1 vs 4+3 rectangle. At a key outside both input layers, inverse Fourier
gives exactly 2*g(y)*Q(N,y−x). No loss can hide in the missing key. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem no_disjoint (hq : IsPrimitiveRoot q 14) (x5 : X.card=5) (y1 : Y.card=1)
    (m4 : M.card=4) (n3 : N.card=3) (sep : Disjoint M N) :
    ¬Signed (-q) X Y M N := by
  have hp := seven_root hq
  have cap : (X ∩ Y).card ≤ N.card := by
    have s := Finset.card_le_card (show X ∩ Y ⊆ Y from fun _ h => (Finset.mem_inter.mp h).2)
    omega
  intro yes
  obtain ⟨F,g,⟨i,live⟩,off,pos,neg⟩ := (Seven.signed_sum_iff hq cap).mp yes
  obtain ⟨y,single⟩ := singleton y1
  have out : ((X ∪ Y)ᶜ : Finset I).Nonempty := by
    have a := Finset.card_union_add_card_inter X Y
    rw [← Finset.card_pos,Finset.card_compl,show Fintype.card I=7 by decide]
    omega
  obtain ⟨x,missing⟩ := out
  have no := Finset.mem_compl.mp missing
  have nx : x ∉ X := fun h => no (Finset.mem_union.mpr (.inl h))
  have ny : x ∉ Y := fun h => no (Finset.mem_union.mpr (.inr h))
  have xy : y≠x := by
    intro eq
    apply ny
    rw [single,eq]
    simp
  have fx : F x=0 := by rw [off x nx,pad,RF.T41.Fourteen.Rows.Four.fill,ite_eq_right ny]
  have outside (t : I) (nt : t ∉ N) : Seven.hat (-q) F t=0 := by
    have mn := (Seven.complementary (X:=M) (Y:=N) (by omega)).mp sep
    apply pos
    rw [mn] at nt
    simpa using nt
  have val (t : I) (ht : t ∈ N) :
      Seven.hat (-q) F t=2*g y*wave (-q) (y*t) := by
    rw [neg t ht,single,rowSum,Finset.sum_singleton,mul_assoc]
  have nonzero : g y≠0 := by
    intro z
    have null (t : I) (_ : t ∈ (Finset.univ : Finset I)) : Seven.hat (-q) F t=0 := by
      by_cases ht : t ∈ N
      · rw [val t ht,z,mul_zero,zero_mul]
      · exact outside t ht
    exact live (prime_force hq (le_refl ((Finset.univ : Finset I).card)) F
      null i (Finset.mem_univ i))
  have eq := recover_seven hp F (by decide : (1:I)≠0) x
  simp only [one_mul] at eq
  change rowSum (-q) Finset.univ (Seven.hat (-q) F) (-x)=7*F x at eq
  rw [fx,mul_zero,trim (-q) _ (Finset.subset_univ N) (fun t _ => outside t)] at eq
  have identify : rowSum (-q) N (Seven.hat (-q) F) (-x)=
      2*g y*Seven.Q (-q) N (y-x) := by
    simp only [rowSum,Seven.Q,part,Finset.mul_sum,sub_zero]
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [val t ht,mul_assoc (2*g y),← join hp,show y*t+t*(-x)=t*(y-x) by ring]
  have z := (mul_eq_zero.mp (identify.symm.trans eq)).resolve_left
    (mul_ne_zero (by norm_num : (2:ℂ)≠0) nonzero)
  have signal := Seven.signal_live hp (Y:=N) (by omega) (by omega) (y-x)
  exact signal (by rw [Seven.sign_ne _ _ (sub_ne_zero.mpr xy),z,mul_zero])

theorem outer_rect (hq : IsPrimitiveRoot q 14) {b : ℕ} (short : b=3 ∨ b=4) :
    priced q 5 1 4 b [(flat,inside)] := by
  intro U V u v
  obtain ⟨x,y⟩ := u.sizes
  obtain ⟨m,n⟩ := v.sizes
  have t := v.size
  have lo := sorted_rank hq U V
  change min (large U) (large V)+min (small U) (small V) ≤ actual q (U,V) at lo
  rw [u.1,u.2,v.1,v.2] at lo
  simp only [value,atKeys,flat,one_mul,add_zero]
  change loss q U V=tag (minor V ⊆ major V)
  apply exact_one (q:=q) (V:=V) u.size (by omega) (by omega)
  rw [signed_at hq,← Seven.common_full]
  have a := Finset.card_union_add_card_inter (major V) (minor V)
  by_cases hit : (minor U).card ≤ (major V ∩ minor V).card
  · rw [column_cut hq hit]
    omega
  · have cap := Finset.card_le_univ (major V ∪ minor V)
    rw [show Fintype.card I=7 by decide] at cap
    have z : (major V ∩ minor V).card=0 := by omega
    have stop := no_disjoint hq x y m (show (minor V).card=3 by omega)
      ((Seven.overlap_zero _ _).mp z)
    exact iff_of_false stop (by omega)

end RF.T41.Fourteen.Rows.SixTally
