module

public import RFT41C14FourAffine

public section

/- A global parity obstruction in Z[ψ] for a primitive seventh root. In particular the proof
does not assert that the last factor is nonzero at each chosen prime over two. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open RF.T41.Fourteen.Newton

variable {ψ : ℂ}

private theorem one_mem (ψ : ℂ) : InOrder ψ 1 := by
  simpa using integer_order ψ 1

private theorem opow {z : ℂ} (hp : IsPrimitiveRoot ψ 7)
    (h : InOrder ψ z) (n : ℕ) : InOrder ψ (z^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem ψ
  | succ n ih => rw [pow_succ]; exact ih.mul h hp

private theorem osub {a b : ℂ} (hp : IsPrimitiveRoot ψ 7)
    (ha : InOrder ψ a) (hb : InOrder ψ b) : InOrder ψ (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add (hb.neg hp)

private theorem even_add {a b : ℂ}
    (ha : GloballyEven ψ a) (hb : GloballyEven ψ b) : GloballyEven ψ (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨x+y,hx.add hy,by ring⟩

private theorem even_sign {a ε : ℂ} (h : InOrder ψ a) (s : ε=1 ∨ ε= -1) :
    GloballyEven ψ (a-ε*a) := by
  rcases s with rfl | rfl
  · exact ⟨0,by simpa using integer_order ψ 0,by ring⟩
  · exact ⟨a,h,by ring⟩

/-- In the whole quotient by (2), r=ψ^(i-j) has
(r−1)(r+r³+r⁵)=−1−2(r+r³+r⁵). Thus the difference is a unit.
The input z itself must belong to the integral order. -/
theorem cancel_even_diff (hp : IsPrimitiveRoot ψ 7) {i j : I} (ne : i ≠ j)
    {z : ℂ} (hz : InOrder ψ z)
    (ev : GloballyEven ψ ((wave ψ i - wave ψ j)*z)) : GloballyEven ψ z := by
  let r := wave ψ (i-j)
  have ir : InOrder ψ r := power_order ψ _
  have nr : r ≠ 1 := by
    simpa [r,show wave ψ 0 = 1 by simp [wave]] using
      distinct hp (sub_ne_zero.mpr ne)
  have e7 : r^7=1 := by
    unfold r wave
    rw [← pow_mul,Nat.mul_comm,pow_mul,hp.pow_eq_one,one_pow]
  have cyc : 1+r+r^2+r^3+r^4+r^5+r^6=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nr)
    rw [mul_zero]
    linear_combination e7
  obtain ⟨w,hw,h⟩ := ev
  have e1 : wave ψ (-j)*wave ψ i = r := by
    rw [← join hp]
    unfold r
    rw [show -j+i=i-j by ring]
  have e2 : wave ψ (-j)*wave ψ j = 1 := by rw [← join hp,neg_add_cancel]; simp [wave]
  have e : (r-1)*z = 2*(wave ψ (-j)*w) := by
    calc
      _ = wave ψ (-j)*((wave ψ i-wave ψ j)*z) := by
        rw [← mul_assoc (wave ψ (-j)),mul_sub,e1,e2]
      _ = _ := by rw [h]; ring
  have ip := (ir.add (opow hp ir 3)).add (opow hp ir 5)
  refine ⟨-(wave ψ (-j)*w+z)*(r+r^3+r^5),
    ((((power_order ψ (-j)).mul hw hp).add hz).neg hp).mul ip hp,?_⟩
  linear_combination z * cyc - (r+r^3+r^5) * e

private theorem period_four (hp : IsPrimitiveRoot ψ 7) {i j k l : I}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ¬ GloballyEven ψ (wave ψ i + (wave ψ j + (wave ψ k + wave ψ l))) := by
  let N : Finset I := {i,j,k,l}
  have n1 : i ∉ ({j,k,l} : Finset I) := by simp [ij,ik,il]
  have n2 : j ∉ ({k,l} : Finset I) := by simp [jk,jl]
  have n3 : k ∉ ({l} : Finset I) := by simp [kl]
  have sz : N.card = 4 := by
    simp only [N,Finset.card_insert_of_notMem n1,Finset.card_insert_of_notMem n2,
      Finset.card_insert_of_notMem n3,Finset.card_singleton]
  have hole : ∃ a : I, a ∉ N := by
    by_contra! h
    have top : N = Finset.univ := by ext i; simp [h i]
    rw [top,Finset.card_univ,show Fintype.card I=7 by decide] at sz
    omega
  have ev := period_odd hp N ⟨i,by simp [N]⟩ hole (by decide : (1:I) ≠ 0)
  simpa only [periodSeven,N,Finset.sum_insert n1,Finset.sum_insert n2,
    Finset.sum_insert n3,Finset.sum_singleton,one_mul] using ev

private def S (s t u : ℂ) := s+t+u
private def T (s t u : ℂ) := s*t+s*u+t*u
private def P (s t u : ℂ) := s*t*u
private def c0 (e : ℕ) (s t u : ℂ) :=
  if e=3 then -P s t u else -P s t u * S s t u
private def c1 (e : ℕ) (s t u : ℂ) :=
  if e=3 then T s t u else T s t u * S s t u - P s t u
private def c2 (e : ℕ) (s t u : ℂ) :=
  if e=3 then -S s t u else T s t u - (S s t u)^2
private def tail (e : ℕ) (s t u x : ℂ) :=
  if e=3 then 1 else x + S s t u

private theorem factor {e : ℕ} (he : e=3 ∨ e=4) (s t u x : ℂ) :
    c0 e s t u + c1 e s t u*x + c2 e s t u*x^2 + x^e =
      (x-s)*((x-t)*((x-u)*tail e s t u x)) := by
  rcases he with rfl|rfl <;> norm_num [c0,c1,c2,tail,P,S,T] <;> ring

private theorem integral_coeff (hp : IsPrimitiveRoot ψ 7) (e : ℕ)
    {s t u x : ℂ} (is' : InOrder ψ s) (it : InOrder ψ t)
    (iu : InOrder ψ u) (ix : InOrder ψ x) :
    InOrder ψ (c0 e s t u) ∧ InOrder ψ (c1 e s t u) ∧
    InOrder ψ (c2 e s t u) ∧ InOrder ψ (tail e s t u x) := by
  have iS : InOrder ψ (S s t u) := (is'.add it).add iu
  have iT : InOrder ψ (T s t u) :=
    ((is'.mul it hp).add (is'.mul iu hp)).add (it.mul iu hp)
  have iP : InOrder ψ (P s t u) := (is'.mul it hp).mul iu hp
  unfold c0 c1 c2 tail
  by_cases h : e=3
  · simp only [ite_eq_left h]
    exact ⟨iP.neg hp,iT,iS.neg hp,one_mem ψ⟩
  · simp only [ite_eq_right h]
    exact ⟨(iP.neg hp).mul iS hp,osub hp (iT.mul iS hp) iP,
      osub hp iT (opow hp iS 2),ix.add iS⟩

private theorem quadratic {A B C s t u : ℂ} (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (hs : A+B*s+C*s^2=0) (ht : A+B*t+C*t^2=0) (hu : A+B*u+C*u^2=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have p : B+C*(s+t)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr st)
    linear_combination hs - ht
  have q : B+C*(s+u)=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr su)
    linear_combination hs - hu
  have hc : C=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr tu)
    linear_combination p - q
  have hb : B=0 := by simpa [hc] using p
  exact ⟨by simpa [hc,hb] using hs,hb,hc⟩

private theorem coefficients {e : ℕ} (he : e=3 ∨ e=4)
    {A B C D s t u : ℂ} (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u)
    (hs : A+B*s+C*s^2+D*s^e=0) (ht : A+B*t+C*t^2+D*t^e=0)
    (hu : A+B*u+C*u^2+D*u^e=0) :
    A=D*c0 e s t u ∧ B=D*c1 e s t u ∧ C=D*c2 e s t u := by
  have recenter (z : ℂ) (hz : A+B*z+C*z^2+D*z^e=0)
      (ann : (z-s)*((z-t)*((z-u)*tail e s t u z))=0) :
      (A-D*c0 e s t u)+(B-D*c1 e s t u)*z+(C-D*c2 e s t u)*z^2=0 := by
    linear_combination hz - D * (factor he s t u z) - D * ann
  have h := quadratic st su tu (recenter s hs (by ring)) (recenter t ht (by ring))
    (recenter u hu (by ring))
  exact ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2.1,sub_eq_zero.mp h.2.2⟩

/-- Three ordinary equations at distinct long nodes. The fourth
node is new; each of its four signs is independently allowed to flip.
Only the normalized cofactor is reduced mod 2, not A,B,C,D. -/
theorem outside_block (hp : IsPrimitiveRoot ψ 7) {e : ℕ} (he : e=3 ∨ e=4)
    {i j k l : I} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    {A B C D α β γ δ : ℂ}
    (ha : α=1 ∨ α= -1) (hb : β=1 ∨ β= -1)
    (hc : γ=1 ∨ γ= -1) (hd : δ=1 ∨ δ= -1)
    (hi : A+B*wave ψ i+C*(wave ψ i)^2+D*(wave ψ i)^e=0)
    (hj : A+B*wave ψ j+C*(wave ψ j)^2+D*(wave ψ j)^e=0)
    (hk : A+B*wave ψ k+C*(wave ψ k)^2+D*(wave ψ k)^e=0)
    (hl : α*A+β*B*wave ψ l+γ*C*(wave ψ l)^2+δ*D*(wave ψ l)^e=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 := by
  let s := wave ψ i
  let t := wave ψ j
  let u := wave ψ k
  let x := wave ψ l
  obtain ⟨a,b,c⟩ := coefficients he (distinct hp ij) (distinct hp ik)
    (distinct hp jk) hi hj hk
  by_cases z : D=0
  · exact ⟨by simp [a,z],by simp [b,z],by simp [c,z],z⟩
  have eq : α*c0 e s t u + β*(c1 e s t u*x) + γ*(c2 e s t u*x^2) + δ*x^e=0 := by
    apply mul_left_cancel₀ z
    dsimp only [s,t,u,x]
    rw [a,b,c] at hl
    linear_combination hl
  obtain ⟨h0,h1,h2,hT⟩ := integral_coeff hp e (power_order ψ i)
    (power_order ψ j) (power_order ψ k) (power_order ψ l)
  have E := even_add (even_add (even_add (even_sign h0 ha)
    (even_sign (h1.mul (power_order ψ l) hp) hb))
    (even_sign (h2.mul (opow hp (power_order ψ l) 2) hp) hc))
    (even_sign (opow hp (power_order ψ l) e) hd)
  change GloballyEven ψ (c0 e s t u-α*c0 e s t u +
    (c1 e s t u*x-β*(c1 e s t u*x)) + (c2 e s t u*x^2-γ*(c2 e s t u*x^2)) +
    (x^e-δ*x^e)) at E
  have non : GloballyEven ψ ((x-s)*((x-t)*((x-u)*tail e s t u x))) := by
    rw [← factor he]
    have nd : c0 e s t u + c1 e s t u*x + c2 e s t u*x^2 + x^e =
        c0 e s t u-α*c0 e s t u +
        (c1 e s t u*x-β*(c1 e s t u*x)) + (c2 e s t u*x^2-γ*(c2 e s t u*x^2)) +
        (x^e-δ*x^e) := by linear_combination eq
    rw [nd]
    exact E
  have iu := (osub hp (power_order ψ l) (power_order ψ k)).mul hT hp
  have it := (osub hp (power_order ψ l) (power_order ψ j)).mul iu hp
  have H := cancel_even_diff hp kl.symm hT
    (cancel_even_diff hp jl.symm iu (cancel_even_diff hp il.symm it non))
  by_cases k3 : e=3
  · exact (one_odd hp (by simpa [tail,k3] using H)).elim
  · apply False.elim
    apply period_four hp il.symm jl.symm kl.symm ij ik jk
    simpa [tail,k3,S,add_assoc] using H

end RF.T41.Fourteen.Rows.Four
