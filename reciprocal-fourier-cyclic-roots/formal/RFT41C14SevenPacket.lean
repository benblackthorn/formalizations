module

public import RFT41C14SevenSum

public section

/- Two omitted frequencies a,b of the long column set. The signs of the inverse atoms are
negative; the full positive response at a,b is seven times their respective amplitudes. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open RF.T41.Fourteen.Rows.Five

variable {q ψ : ℂ} {X Y M N : Finset I} {a b : I} {A B : ℂ}

/-- Linear combination of two negative-frequency waves. -/
@[expose] def packet (ψ : ℂ) (a b : I) (A B : ℂ) (x : I) :=
  A*wave ψ (a*(-x))+B*wave ψ (b*(-x))

private def spikes (a b : I) (A B : ℂ) (i : I) :=
  (if i=a then A else 0)+(if i=b then B else 0)

theorem response (hp : IsPrimitiveRoot ψ 7) (a b : I) (A B : ℂ) (t : I) :
    hat ψ (packet ψ a b A B) t =
      7*((if t=a then A else 0)+(if t=b then B else 0)) := by
  have single (i x : I) (c : ℂ) :
      (∑ u : I, (if u=i then c else 0)*wave ψ (u*(-x)))=c*wave ψ (i*(-x)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro u _ n; simp [n]
    · simp
  have e : packet ψ a b A B =
      fun x => rowSum ψ Finset.univ (spikes a b A B) (-x) := by
    funext x
    simp only [packet,rowSum,spikes,add_mul,Finset.sum_add_distrib,single]
  rw [e]
  have e₁ := recover_seven hp (spikes a b A B) (by decide : (-1:I)≠0) t
  simp only [neg_one_mul,neg_neg] at e₁
  exact e₁

theorem packet_live (hp : IsPrimitiveRoot ψ 7) (ab : a≠b) (nz : A≠0 ∨ B≠0) :
    ∃ i, packet ψ a b A B i≠0 := by
  by_contra! null
  have z (t : I) : hat ψ (packet ψ a b A B) t=0 :=
    zero_sum ψ (X:=Finset.univ) (f:=packet ψ a b A B) (fun i _ => null i) t
  rcases nz with x|y
  · have h := z a
    rw [response hp,ite_eq_left rfl,ite_eq_right ab,add_zero] at h
    exact (mul_ne_zero (by norm_num : (7:ℂ)≠0) x) h
  · have h := z b
    rw [response hp,ite_eq_right ab.symm,ite_eq_left rfl,zero_add] at h
    exact (mul_ne_zero (by norm_num : (7:ℂ)≠0) y) h

theorem from_long (hp : IsPrimitiveRoot ψ 7) (ab : a≠b) (miss : Mᶜ={a,b})
    (F : I → ℂ) (pos : ∀ t ∈ M,hat ψ F t=0) :
    packet ψ a b (hat ψ F a) (hat ψ F b) = fun x => 7 * F x := by
  funext x
  have zero (t : I) (_ : t ∈ (Finset.univ : Finset I)) (ht : t ∉ Mᶜ) :
      hat ψ F t=0 := pos t (by simpa using ht)
  have eq := recover_seven hp F (by decide : (1:I)≠0) x
  simp only [one_mul] at eq
  rw [← eq]
  change _ = rowSum ψ Finset.univ (hat ψ F) (-x)
  rw [trim ψ _ (Finset.subset_univ Mᶜ) zero,two_sum ab miss]; rfl

/-- No division by a coefficient that might vanish. In the
forward direction both actual components get the factor seven. -/
theorem packet_iff (hq : IsPrimitiveRoot q 14)
    (cap : (X ∩ Y).card ≤ N.card) (ab : a≠b) (miss : Mᶜ={a,b}) :
    Signed (-q) X Y M N ↔
      ∃ (A B : ℂ) (g : I → ℂ), (A≠0 ∨ B≠0) ∧
        matchOff X Y (packet (-q) a b A B) g ∧
        matchShort (-q) Y N (packet (-q) a b A B) g := by
  have hp := seven_root hq
  rw [signed_sum_iff hq cap]
  constructor
  · rintro ⟨F,g,⟨x,nz⟩,off,pos,neg⟩
    have e := from_long hp ab miss F pos
    refine ⟨hat (-q) F a,hat (-q) F b,fun i => 7*g i,?_,?_,?_⟩
    · by_contra! z
      have hx := congrFun e x
      rw [packet,z.1,z.2,zero_mul,zero_mul,zero_add] at hx
      exact (mul_ne_zero (by norm_num : (7:ℂ)≠0) nz) hx.symm
    · intro i hi
      rw [e]
      change 7*F i=_
      rw [off i hi]
      by_cases y : i ∈ Y <;> simp [pad,RF.T41.Fourteen.Rows.Four.fill,y]
    · intro t ht
      rw [e,hat,scale_sum,scale_sum]
      have d := neg t ht
      unfold hat at d
      linear_combination 7*d
  · rintro ⟨A,B,g,nz,off,neg⟩
    refine ⟨_,g,packet_live hp ab nz,off,?_,neg⟩
    intro t ht
    have no : t ∉ Mᶜ := fun e => Finset.mem_compl.mp e ht
    rw [miss] at no
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at no
    rw [response hp,ite_eq_right no.1,ite_eq_right no.2,zero_add,mul_zero]

end RF.T41.Fourteen.Rows.Seven
