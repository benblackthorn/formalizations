module

public import RFT41C14SevenDisjoint

public section

/- Signed determinant on the disjoint row branch: any coincidence between the short target pair
and omitted long pair is impossible in the entire dyadic quotient, not necessarily at each
chosen prime above two. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five

variable {ψ : ℂ} {Y M N : Finset I} {a b y z : I}

theorem Q_order (ψ : ℂ) (y3 : Y.card=3) (t : I) : InOrder ψ (Q ψ Y t) := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp y3
  have h : i ∉ ({j,k} : Finset I) := by simp [ij,ik]
  have p : j ∉ ({k} : Finset I) := by simp [jk]
  rw [Q,part,Finset.sum_insert h,Finset.sum_insert p,Finset.sum_singleton]
  exact (power_order ψ _).add ((power_order ψ _).add (power_order ψ _))

theorem Q_odd (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    {t : I} (nz : t≠0) : ¬GloballyEven ψ (Q ψ Y t) := by
  have live := Finset.card_pos.mp (show 0<Y.card by omega)
  have hole : ∃ i : I, i ∉ Y := by
    by_contra! h
    have top : Y=Finset.univ := by ext j; simp [h j]
    rw [top,Finset.card_univ,show Fintype.card I=7 by decide] at y3
    omega
  simpa only [Q,part,periodSeven,sub_zero,mul_comm] using period_odd hp Y live hole nz

private theorem one_against_two (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    {u v : I} (um : u≠0) (vm : v≠0) (t : I) :
    signHat ψ Y t≠signHat ψ Y u * signHat ψ Y v := by
  intro e
  have prod := (Q_order ψ y3 u).mul (Q_order ψ y3 v) hp
  by_cases tz : t=0
  · have c : InOrder ψ 2 := by simpa using integer_order ψ 2
    rw [tz,sign_zero ψ y3,sign_ne ψ Y um,sign_ne ψ Y vm] at e
    exact one_odd hp ⟨2*(Q ψ Y u*Q ψ Y v),c.mul prod hp,by linear_combination e⟩
  · rw [sign_ne ψ Y tz,sign_ne ψ Y um,sign_ne ψ Y vm] at e
    apply Q_odd hp y3 tz
    refine ⟨-(Q ψ Y u*Q ψ Y v),prod.neg hp,?_⟩
    apply mul_left_cancel₀ (by norm_num : (2:ℂ)≠0)
    linear_combination -e

/-- Each of the two selected positions avoids both omitted positions. -/
structure Clear (a b y z : I) : Prop where
  ya : y≠a
  yb : y≠b
  za : z≠a
  zb : z≠b

theorem clear_iff (miss : Mᶜ={a,b}) (short : N={y,z}) :
    Clear a b y z ↔ N ⊆ M := by
  have mem (i : I) : i ∈ M ↔ i≠a ∧ i≠b := by
    have eq : i ∉ M ↔ i=a ∨ i=b := by
      rw [← Finset.mem_compl,miss,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [short]
  constructor
  · intro c i hi
    apply (mem i).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨c.ya,c.yb⟩
    · exact ⟨c.za,c.zb⟩
  · intro inc
    have L := (mem y).mp (inc (by simp))
    have R := (mem z).mp (inc (by simp))
    exact ⟨L.1,L.2,R.1,R.2⟩

theorem cross_clear (hp : IsPrimitiveRoot ψ 7) (y3 : Y.card=3)
    (ab : a≠b) (yz : y≠z) (eq : Cross ψ Y a b y z) : Clear a b y z := by
  unfold Cross at eq
  constructor
  · intro e
    subst y
    rw [sub_self,sign_zero ψ y3,one_mul] at eq
    exact one_against_two hp y3 (sub_ne_zero.mpr ab) (sub_ne_zero.mpr yz.symm) _ eq
  · intro e
    subst y
    rw [sub_self,sign_zero ψ y3,one_mul] at eq
    exact one_against_two hp y3 (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr yz.symm) _ eq.symm
  · intro e
    subst z
    rw [sub_self,sign_zero ψ y3,mul_one] at eq
    exact one_against_two hp y3 (sub_ne_zero.mpr yz) (sub_ne_zero.mpr ab) _ eq.symm
  · intro e
    subst z
    rw [sub_self,sign_zero ψ y3,mul_one] at eq
    exact one_against_two hp y3 (sub_ne_zero.mpr yz) (sub_ne_zero.mpr ab.symm) _ eq

theorem clean_product (ψ : ℂ) (Y : Finset I) (c : Clear a b y z) :
    Cross ψ Y a b y z ↔ Q ψ Y (y-a)*Q ψ Y (z-b)=Q ψ Y (y-b)*Q ψ Y (z-a) := by
  rw [Cross,sign_ne ψ Y (sub_ne_zero.mpr c.ya),sign_ne ψ Y (sub_ne_zero.mpr c.zb),
    sign_ne ψ Y (sub_ne_zero.mpr c.yb),sign_ne ψ Y (sub_ne_zero.mpr c.za)]
  constructor
  · intro e
    apply mul_left_cancel₀ (by norm_num : (4:ℂ)≠0)
    linear_combination e
  · intro e
    linear_combination 4*e

end RF.T41.Fourteen.Rows.Seven
