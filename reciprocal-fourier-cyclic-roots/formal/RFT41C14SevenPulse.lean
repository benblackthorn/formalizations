module

public import RFT41C14SevenBorder

public section

/- A single shared row permits elimination of its unknown coefficient before any parity
argument. Once eliminated, the two spectral pulses cannot have an even difference unless both
pulses are zero. The coefficient ring is the whole integer order. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five

variable {ψ : ℂ} {X Y : Finset I} {h e i j d a b y z : I}

/-- Seven times the signed wave contributions at the two selected frequencies. -/
def pulse (ψ : ℂ) (d a b t : I) :=
  7*((if t=a then wave ψ (a*d) else 0)-(if t=b then wave ψ (b*d) else 0))

theorem pulse_fee (hp : IsPrimitiveRoot ψ 7) (h e i j a b t : I) :
    fee ψ (basis ψ h a b) e i j t=pulse ψ (h-e) a b t -
      2*tailCost ψ (basis ψ h a b) e i j t := by
  rw [fee]
  have p (c : I) : (if t=c then wave ψ (c*h) else 0)*wave ψ (e*(-t)) =
      if t=c then wave ψ (c*(h-e)) else 0 := by
    by_cases n : t=c
    · rw [ite_eq_left n,ite_eq_left n,n,← join hp,show c*h+e*(-c)=c*(h-e) by ring]
    · rw [ite_eq_right n,ite_eq_right n,zero_mul]
  have n : (if t=b then -wave ψ (b*h) else 0)=
      -(if t=b then wave ψ (b*h) else 0) := by split_ifs <;> ring
  rw [basis,response hp,n,mul_assoc,add_mul,neg_mul,p,p,pulse,sub_eq_add_neg
    (if t=a then wave ψ (a*(h-e)) else 0) (if t=b then wave ψ (b*(h-e)) else 0)]

private theorem integral_tail (hp : IsPrimitiveRoot ψ 7) (h e i j a b t : I) :
    InOrder ψ (tailCost ψ (basis ψ h a b) e i j t) := by
  have ok (u : I) : InOrder ψ (basis ψ h a b u) := by
    rw [basis_value hp,sub_eq_add_neg]
    exact (power_order ψ _).add ((power_order ψ _).neg hp)
  exact ((ok i).mul (power_order ψ _) hp).add ((ok j).mul (power_order ψ _) hp)

private theorem even_neg (hp : IsPrimitiveRoot ψ 7) {v : ℂ} (ev : GloballyEven ψ v) :
    GloballyEven ψ (-v) := by
  obtain ⟨x,hx,eq⟩ := ev
  exact ⟨-x,hx.neg hp,by linear_combination -eq⟩

private theorem reduce_seven (hp : IsPrimitiveRoot ψ 7) {v : ℂ} (iv : InOrder ψ v)
    (even : GloballyEven ψ (7*v)) : GloballyEven ψ v := by
  obtain ⟨x,hx,eq⟩ := even
  have c : InOrder ψ (-3) := by simpa using integer_order ψ (-3)
  exact ⟨x+(-3)*v,hx.add (c.mul iv hp),by linear_combination eq⟩

private theorem odd_pair (hp : IsPrimitiveRoot ψ 7) (ab : a≠b) :
    ¬ GloballyEven ψ (wave ψ a+wave ψ b) := by
  have sz : ({a,b}:Finset I).card=2 := Finset.card_eq_two.mpr ⟨a,b,ab,rfl⟩
  have hole : ∃ k : I, k ∉ ({a,b}:Finset I) := by
    by_contra! all
    have top : ({a,b}:Finset I)=Finset.univ := by ext i; simp [all i]
    rw [top,Finset.card_univ,show Fintype.card I=7 by decide] at sz
    omega
  have p := period_odd hp {a,b} ⟨a,by simp⟩ hole (by decide : (1:I)≠0)
  simpa only [periodSeven,Finset.sum_insert (show a ∉ ({b}:Finset I) by simp [ab]),
    Finset.sum_singleton,one_mul,mul_one] using p

private theorem odd_wave (hp : IsPrimitiveRoot ψ 7) (i : I) :
    ¬ GloballyEven ψ (wave ψ i) := by
  intro bad
  obtain ⟨x,hx,eq⟩ := bad
  have e : wave ψ i * wave ψ (-i)=1 := by rw [← join hp,add_neg_cancel]; simp [wave]
  apply one_odd hp
  refine ⟨x*wave ψ (-i),hx.mul (power_order ψ _) hp,?_⟩
  linear_combination wave ψ (-i)*eq-e

private theorem first_off (hp : IsPrimitiveRoot ψ 7) (dn : d≠0)
    (ab : a≠b) (yz : y≠z)
    (ev : GloballyEven ψ (pulse ψ d a b y-pulse ψ d a b z)) : y≠a := by
  intro e
  subst y
  by_cases zb : z=b
  · subst z
    have ne : a*d≠b*d := fun u => ab (mul_right_cancel₀ dn u)
    apply odd_pair hp ne
    apply reduce_seven hp ((power_order ψ _).add (power_order ψ _))
    rw [show 7*(wave ψ (a*d)+wave ψ (b*d))=
        pulse ψ d a b a-pulse ψ d a b b by simp [pulse,ab,ab.symm]; ring]
    exact ev
  · apply odd_wave hp (a*d)
    apply reduce_seven hp (power_order ψ _)
    simpa [pulse,ab,yz.symm,zb] using ev

private theorem pulse_clear (hp : IsPrimitiveRoot ψ 7) (dn : d≠0)
    (ab : a≠b) (yz : y≠z)
    (ev : GloballyEven ψ (pulse ψ d a b y-pulse ψ d a b z)) : Clear a b y z := by
  have swap (t : I) : pulse ψ d b a t= -pulse ψ d a b t := by unfold pulse; ring
  have rev : GloballyEven ψ (pulse ψ d a b z-pulse ψ d a b y) := by
    rw [← neg_sub]
    exact even_neg hp ev
  refine ⟨first_off hp dn ab yz ev,first_off hp dn ab.symm yz ?_,
    first_off hp dn ab yz.symm rev,first_off hp dn ab.symm yz.symm ?_⟩
  · rw [swap,swap,show -pulse ψ d a b y- -pulse ψ d a b z =
      pulse ψ d a b z-pulse ψ d a b y by ring]
    exact rev
  · rw [swap,swap,show -pulse ψ d a b z- -pulse ψ d a b y =
      pulse ψ d a b y-pulse ψ d a b z by ring]
    exact ev

theorem fee_clear (hp : IsPrimitiveRoot ψ 7) (s : Single X Y h e i j)
    (ab : a≠b) (yz : y≠z) :
    fee ψ (basis ψ h a b) e i j y=fee ψ (basis ψ h a b) e i j z ↔
    Clear a b y z ∧ tailCost ψ (basis ψ h a b) e i j y=
      tailCost ψ (basis ψ h a b) e i j z := by
  rw [pulse_fee hp,pulse_fee hp]
  have pair (c : Clear a b y z) : pulse ψ (h-e) a b y=0 ∧ pulse ψ (h-e) a b z=0 :=
    by simp [pulse,c.ya,c.yb,c.za,c.zb]
  constructor
  · intro eq
    have ev : GloballyEven ψ (pulse ψ (h-e) a b y-pulse ψ (h-e) a b z) := by
      refine ⟨tailCost ψ (basis ψ h a b) e i j y-tailCost ψ (basis ψ h a b) e i j z,?_,?_⟩
      · rw [sub_eq_add_neg]
        exact (integral_tail hp _ _ _ _ _ _ _).add ((integral_tail hp _ _ _ _ _ _ _).neg hp)
      · linear_combination eq
    have c := pulse_clear hp (sub_ne_zero.mpr s.distinct.1.symm) ab yz ev
    rw [(pair c).1,(pair c).2] at eq
    refine ⟨c,?_⟩
    apply mul_left_cancel₀ (by norm_num : (2:ℂ)≠0)
    linear_combination -eq
  · rintro ⟨c,eq⟩
    rw [(pair c).1,(pair c).2,eq]

end RF.T41.Fourteen.Rows.Seven
