module

public import RFT41C14FivePlateau

public section

/- A signed word is first compared over the integers. The variable t below is an exponent class;
t^3 is not a specialization of a primitive seventh root to a field of characteristic seven. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {X Y M T : Finset I} {h n z r s : I}

/-- The integer indicator of the single key l. -/
@[expose] def atKey (l t : I) : ℤ := if l=t then 1 else 0

private theorem price {R : Type} [CommRing R] (f : I → R) (h z : I) (T : Finset I) :
    (∑ l : I, ((part (atKey l) h z T : ℤ) : R)*f l) = part f h z T := by
  unfold part
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single ((i-h)*z)]
  · simp [atKey]
  · intro l _ ne
    simp [atKey,ne]
  · simp

private theorem word_price {R : Type} [CommRing R] (f : I → R) (h z : I)
    (X Y : Finset I) :
    (∑ l : I, ((skew (atKey l) h z X Y : ℤ) : R)*f l) = skew f h z X Y := by
  simp only [skew,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,price]

theorem prices_agree (hp : IsPrimitiveRoot ψ 7)
    (e : skew (wave ψ) h r X Y=skew (wave ψ) h s X Y)
    {R : Type} [CommRing R] (f : I → R) : skew f h r X Y=skew f h s X Y := by
  let c (l : I) := skew (atKey l) h r X Y - skew (atKey l) h s X Y
  have calc_price {K : Type} [CommRing K] (g : I → K) :
      (∑ l : I, (c l : K)*g l)=skew g h r X Y-skew g h s X Y := by
    simp only [c,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,word_price]
  have zero : spec ψ c 1=0 := by
    simp only [spec,mul_one]
    rw [calc_price,e,sub_self]
  have mass : (∑ l : I, c l)=0 := by
    simpa [skew,part] using calc_price (fun _ => (1:ℤ))
  have null := spec_one_aug_zero ψ hp c zero mass
  exact sub_eq_zero.mp ((calc_price f).symm.trans (by simp [null]))

/-- Reflection about the only target hole pairs the odd summands
over X∪Y. It need not interchange the actual sets X and Y. -/
theorem Twins.odd (w : Twins X Y h) (f : I → I)
    (sgn : ∀ t, f (-t)= -f t) (zero : f 0=0) :
    part f h 1 X + part f h 1 Y=0 := by
  let g := fun x : I => f (x-h)
  let p : I ≃ I := ⟨fun x => 2*h-x,fun x => 2*h-x,
    by intro x; ring,by intro x; ring⟩
  have ne : (∑ x : I, g x)=0 := by
    have a := Equiv.sum_comp p g
    have b (x : I) : g (p x)= -g x := by
      change f (2*h-x-h)= -f (x-h)
      rw [show 2*h-x-h= -(x-h) by ring,sgn]
    simp only [b,Finset.sum_neg_distrib] at a
    apply mul_left_cancel₀ (by decide : (2:I)≠0)
    linear_combination -a
  rw [w.split] at ne
  simpa only [part,g,mul_one,sub_self,zero,zero_add] using ne

private theorem linear_part (size : T.card=3) (h z : I) :
    part (fun a : I => a) h z T=(total T-3*h)*z := by
  rw [part,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,size,nsmul_eq_mul]
  simp [total]

theorem first_balance (hp : IsPrimitiveRoot ψ 7) (w : Twins X Y h)
    (ne : r≠s) (e : skew (wave ψ) h r X Y=skew (wave ψ) h s X Y) :
    total X=3*h ∧ total Y=3*h := by
  have same := prices_agree hp e (fun a : I => a)
  rw [skew,skew,linear_part w.x3,linear_part w.y3,
      linear_part w.x3,linear_part w.y3] at same
  have eq : total X=total Y := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination same
  have odd := w.odd (fun a => a) (fun _ => rfl) rfl
  rw [linear_part w.x3,linear_part w.y3,← eq] at odd
  have bal : total X=3*h := by
    apply mul_left_cancel₀ (by decide : (2:I)≠0)
    linear_combination odd
  exact ⟨bal,eq.symm.trans bal⟩

theorem third_live (x3 : X.card=3) (miss : h ∉ X) (bal : total X=3*h) :
    part (fun a : I => a^3) h 1 X≠0 := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp x3
  have aa : a ∉ ({b,c} : Finset I) := by simp [ab,ac]
  have bb : b ∉ ({c} : Finset I) := by simp [bc]
  have sa : a-h≠0 := sub_ne_zero.mpr (by intro e; apply miss; rw [← e]; simp)
  have sb : b-h≠0 := sub_ne_zero.mpr (by intro e; apply miss; rw [← e]; simp)
  have sc : c-h≠0 := sub_ne_zero.mpr (by intro e; apply miss; rw [← e]; simp)
  rw [total,Finset.sum_insert aa,Finset.sum_insert bb,Finset.sum_singleton] at bal
  have sum : (a-h)+(b-h)+(c-h)=0 := by linear_combination bal
  rw [part,Finset.sum_insert aa,Finset.sum_insert bb,Finset.sum_singleton]
  simp only [mul_one]
  have fact : (a-h)^3+((b-h)^3+(c-h)^3)=3*(a-h)*(b-h)*(c-h) := by
    linear_combination ((a-h)^2+(b-h)^2+(c-h)^2-
      (a-h)*(b-h)-(a-h)*(c-h)-(b-h)*(c-h))*sum
  rw [fact]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (3:I)≠0) sa) sb) sc

theorem third_balance (hp : IsPrimitiveRoot ψ 7) (w : Twins X Y h)
    (bal : total X=3*h) (e : skew (wave ψ) h r X Y=skew (wave ψ) h s X Y) :
    r^3=s^3 := by
  let cube := fun a : I => a^3
  have odd := w.odd cube (by intro t; unfold cube; ring) (by simp [cube])
  have factor (z : I) (T : Finset I) : part cube h z T=part cube h 1 T*z^3 := by
    simp only [part,cube,mul_one,mul_pow,Finset.sum_mul]
  have b (z : I) : skew cube h z X Y=2*part cube h 1 X*z^3 := by
    rw [skew,factor z X,factor z Y]
    linear_combination -(z^3)*odd
  have same := prices_agree hp e cube
  rw [b,b] at same
  exact mul_left_cancel₀
    (mul_ne_zero (by decide : (2:I)≠0) (third_live w.x3 w.miss.1 bal)) same

end RF.T41.Fourteen.Rows.Five
