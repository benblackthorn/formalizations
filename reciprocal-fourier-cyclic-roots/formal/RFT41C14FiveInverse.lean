module

public import RFT41C14FiveFirst

public section

/- Order-seven synthesis and analysis with the same primitive wave. No division by 7 and no
assumption that the singleton belongs to the long set in the source. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {ψ q : ℂ} {M X Y : Finset I} {h n : I}

private theorem orth (hp : IsPrimitiveRoot ψ 7) (z : I) :
    (∑ t : I, wave ψ (t*z))=if z=0 then 7 else 0 := by
  by_cases eq : z=0
  · simp [eq,wave,show Fintype.card I=7 by decide]
  rw [ite_eq_right eq]
  have ne : wave ψ z≠1 := by
    simpa [show wave ψ 0=1 by simp [wave]] using distinct hp eq
  have per : (∑ t : I, wave ψ (t*z))*wave ψ z=∑ t : I, wave ψ (t*z) := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ t : I, wave ψ ((t+1)*z) := by
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [add_mul,one_mul,join hp]
      _ = _ := Equiv.sum_comp (Equiv.addRight (1:I)) (fun t => wave ψ (t*z))
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [mul_sub,per,mul_one,sub_self,zero_mul]

/-- s=1 is the vanishing test on omitted coefficients.
s=-1 reconstructs the prescribed opposite signs. -/
theorem recover_seven (hp : IsPrimitiveRoot ψ 7) (F : I → ℂ)
    {s : I} (nz : s≠0) (x : I) :
    rowSum ψ Finset.univ (fun t => rowSum ψ Finset.univ F (s*t)) (-(s*x))=7*F x := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simp only [rowSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have one (i : I) :
      (∑ t : I, F i * wave ψ (i*(s*t)) * wave ψ (t*(-(s*x)))) =
        F i*(if s*(i-x)=0 then 7 else 0) := by
    rw [← orth hp,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [mul_assoc,← join hp,show i*(s*t)+t*(-(s*x))=t*(s*(i-x)) by ring]
  simp_rw [one]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro i _ ne
    rw [ite_eq_right (mul_ne_zero nz (sub_ne_zero.mpr ne)),mul_zero]
  · simp

/-- Full row sum at the negated frequency. -/
@[expose] def reverseWave (ψ : ℂ) (H : I → ℂ) (i : I) :=
  rowSum ψ Finset.univ H (-i)

/-- Opposite prescribed multiples of one wave on the two subsets. -/
@[expose] def Imposed (ψ : ℂ) (X Y : Finset I) (n : I) (d : ℂ) (H : I → ℂ) : Prop :=
  (∀ x ∈ X, H x= -d * wave ψ (n*x)) ∧ (∀ y ∈ Y, H y=d * wave ψ (n*y))

theorem spectral_iff (hq : IsPrimitiveRoot q 14)
    (m4 : M.card=4) (six : (X ∪ Y).card=6) :
    Signed (-q) M {n} X Y ↔
      ∃ (d : ℂ) (H : I → ℂ), d≠0 ∧ Imposed (-q) X Y n d H ∧
        ∀ i ∈ Mᶜ, reverseWave (-q) H i=0 := by
  have hp := seven_root hq
  constructor
  · rintro ⟨f,g,nz,pos,neg⟩
    let H := rowSum (-q) M f
    have im : Imposed (-q) X Y n (g n) H := by
      constructor
      · intro x hx
        have p := pos x hx
        rw [show rowSum (-q) {n} g x=g n*wave (-q) (n*x) by simp [rowSum]] at p
        unfold H
        linear_combination p
      · intro y hy
        have p := neg y hy
        rw [show rowSum (-q) {n} g y=g n*wave (-q) (n*y) by simp [rowSum]] at p
        exact sub_eq_zero.mp p
    refine ⟨g n,H,?_,im,?_⟩
    · intro z
      have vanish : ∀ t ∈ X ∪ Y, H t=0 := by
        intro t ht
        rcases Finset.mem_union.mp ht with u|u
        · rw [im.1 t u,z]; ring
        · rw [im.2 t u,z]; ring
      have null := prime_force hq (show M.card ≤ (X ∪ Y).card by omega) f vanish
      rcases nz with ⟨i,hi,nn⟩|⟨i,hi,nn⟩
      · exact nn (null i hi)
      · exact nn ((congrArg g (Finset.mem_singleton.mp hi)).trans z)
    · intro i hi
      have e := recover_seven hp (pad M f) (by decide : (1:I)≠0) i
      simp only [one_mul,sum_pad (-q) f (Finset.subset_univ M)] at e
      have z : pad M f i=0 := by simp [pad,RF.T41.Fourteen.Rows.Four.fill,Finset.mem_compl.mp hi]
      rw [z,mul_zero] at e
      exact e
  · rintro ⟨d,H,nz,im,off⟩
    let f := reverseWave (-q) H
    have all (x : I) : rowSum (-q) M f x=7*H x := by
      rw [← trim (-q) f (Finset.subset_univ M)
        (fun i _ hi => off i (Finset.mem_compl.mpr hi))]
      have e := recover_seven hp H (by decide : (-1:I)≠0) x
      simp only [neg_one_mul,neg_neg] at e
      exact e
    refine ⟨f,fun _ => 7*d,
      Or.inr ⟨n,Finset.mem_singleton_self n,mul_ne_zero (by norm_num) nz⟩,?_,?_⟩
    · intro x hx
      rw [all,im.1 x hx]
      simp only [rowSum,Finset.sum_singleton]
      ring
    · intro y hy
      rw [all,im.2 y hy]
      simp only [rowSum,Finset.sum_singleton]
      ring

end RF.T41.Fourteen.Rows.Five
