module

public import RFT41C14SevenLower

public section

/- The 6+1 column profile when no source key is repeated. One missing frequency leaves one
ordinary inverse wave; the coefficient comparison is still on the literal signs. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem lone_packet {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) {a : I}
    (miss : Mᶜ={a}) (F : I → ℂ) (pos : ∀ t ∈ M,hat ψ F t=0) :
    packet ψ a a (hat ψ F a) 0 = fun x => 7*F x := by
  funext x
  have zero (t : I) (_ : t ∈ (Finset.univ : Finset I)) (ht : t ∉ Mᶜ) :
      hat ψ F t=0 := pos t (by simpa using ht)
  have eq := recover_seven hp F (by decide : (1:I)≠0) x
  simp only [one_mul] at eq
  rw [← eq]
  change _ = rowSum ψ Finset.univ (hat ψ F) (-x)
  rw [trim ψ _ (Finset.subset_univ Mᶜ) zero,miss,rowSum,Finset.sum_singleton,
      packet,zero_mul,add_zero]

theorem signal_live {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7)
    (present : 0<Y.card) (proper : Y.card<7) (s : I) :
    signHat ψ Y s≠0 := by
  by_cases at0 : s=0
  · have count : Q ψ Y 0=(Y.card:ℂ) := by simp [Q,part,wave]
    rw [at0,signHat,ite_eq_left rfl,count]
    intro bad
    have same : (7:ℂ)=2*(Y.card:ℂ) := sub_eq_zero.mp bad
    have impossible : 7=2*Y.card := by exact_mod_cast same
    omega
  · rw [sign_ne ψ Y at0]
    apply mul_ne_zero (by norm_num)
    have out : ∃ i : I, i ∉ Y := by
      by_contra! h
      have top : Y=Finset.univ := by ext j; simp [h j]
      rw [top,Finset.card_univ,show Fintype.card I=7 by decide] at proper
      omega
    have odd : ¬GloballyEven ψ (Q ψ Y s) := by
      simpa only [Q,part,periodSeven,sub_zero,mul_comm] using
        period_odd hp Y (Finset.card_pos.mp present) out at0
    intro z
    exact odd ⟨0,by simpa using integer_order ψ 0,by rw [z,mul_zero]⟩

theorem singleton_disjoint (hq : IsPrimitiveRoot q 14)
    (lo : 0<Y.card) (hi : Y.card<7) (m6 : M.card=6) (n1 : N.card=1)
    (sep : Disjoint X Y) : ¬Signed (-q) X Y M N := by
  have hp := seven_root hq
  obtain ⟨a,miss⟩ := singleton (show (Mᶜ : Finset I).card=1 by
    rw [Finset.card_compl,m6,show Fintype.card I=7 by decide])
  obtain ⟨n,short⟩ := singleton n1
  have cap : (X ∩ Y).card ≤ N.card := by rw [(overlap_zero X Y).mpr sep]; omega
  intro yes
  obtain ⟨F,g,⟨x,nz⟩,off,pos,neg⟩ := (signed_sum_iff hq cap).mp yes
  have pkt := lone_packet hp miss F pos
  have live : hat (-q) F a≠0 := by
    intro bad
    have h := congrFun pkt x
    simp only [packet,bad,zero_mul,zero_add] at h
    exact (mul_ne_zero (by norm_num : (7:ℂ)≠0) nz) h.symm
  have sg := signal hp Y a a (hat (-q) F a) 0 n
  have eq : rowSum (-q) Y F n=rowSum (-q) Y g n := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [off i (fun h => Finset.disjoint_left.mp sep h hi)]
    simp [pad,RF.T41.Fourteen.Rows.Four.fill,hi]
  rw [pkt,zero_mul,add_zero,hat,scale_sum,scale_sum,eq] at sg
  have val := neg n (by rw [short]; simp)
  unfold hat at val
  exact (mul_ne_zero live (signal_live hp lo hi (n-a))) (by linear_combination 7*val-sg)

theorem lone_rank (hq : IsPrimitiveRoot q 14) (r k : Bool)
    (size : U.card=7) (positive : 0<width U (!r)) (proper : width U (!r)<7)
    (wing : Wing 7 k V) :
    actual q (U,V)=7-((keys U r ∩ keys U (!r)).card-1) := by
  by_cases a : (keys U r ∩ keys U (!r)).Nonempty
  · rw [singleton_intersect hq r k size wing a]
    have g := Finset.card_union_add_card_inter (keys U r) (keys U (!r))
    rw [key_sum,size] at g
    have n := Finset.card_pos.mpr a
    omega
  · have zero : (keys U r ∩ keys U (!r)).card=0 := by
      have no : ¬ 0 < (keys U r ∩ keys U (!r)).card := fun h => a (Finset.card_pos.mp h)
      omega
    have sum := width_sum V k
    rw [wing.1,wing.2] at sum
    have no : ¬actual q (U,V)<U.card := by
      rw [oriented hq r k]
      exact singleton_disjoint hq (by rw [keys_card]; exact positive)
        (by rw [keys_card]; exact proper) (by rw [keys_card]; omega)
        (by rw [keys_card,wing.2]) ((overlap_zero _ _).mp zero)
    have up : actual q (U,V) ≤ U.card := by
      simpa [actual] using Matrix.rank_le_card_height (physical q U V)
    omega

end RF.T41.Fourteen.Rows.Seven
