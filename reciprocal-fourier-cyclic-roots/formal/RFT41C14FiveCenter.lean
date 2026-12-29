module

public import RFT41C14FiveMoments

public section

/- Geometric characterization of the disjoint triple targets, separate from counting or folding.
-/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {X Y M T : Finset I} {h n i j k : I}

private theorem cubic_shell (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (u : i^3=j^3) (v : i^3=k^3) : i+j+k=0 ∧ i≠0 ∧ j≠0 ∧ k≠0 := by
  have ijq : i^2+i*j+j^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ij)
    linear_combination u
  have ikq : i^2+i*k+k^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ik)
    linear_combination v
  have sum : i+j+k=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr jk)
    linear_combination ijq-ikq
  have nz : i≠0 := by
    intro eq
    have z : j≠0 := fun g => ij (g.trans eq.symm).symm
    exact pow_ne_zero 3 z (by simpa [eq] using u.symm)
  refine ⟨sum,nz,?_,?_⟩
  · intro e
    exact pow_ne_zero 3 nz (by simpa [e] using u)
  · intro e
    exact pow_ne_zero 3 nz (by simpa [e] using v)

private theorem gaps (x : T.card=3) (n : I) :
    ∃ i j k : I, T={i,j,k} ∧ n-i≠n-j ∧ n-i≠n-k ∧ n-j≠n-k ∧
      ((n-i)+(n-j)+(n-k)=0 ↔ total T=3*n) := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp x
  refine ⟨i,j,k,rfl,fun e => ij (by linear_combination -e),
    fun e => ik (by linear_combination -e),fun e => jk (by linear_combination -e),?_⟩
  have a : i ∉ ({j,k} : Finset I) := by simp [ij,ik]
  have b : j ∉ ({k} : Finset I) := by simp [jk]
  rw [total,Finset.sum_insert a,Finset.sum_insert b,Finset.sum_singleton]
  constructor <;> intro e <;> linear_combination -e

private theorem to_far (hp : IsPrimitiveRoot ψ 7) (w : Twins X Y h)
    (m4 : M.card=4) (p : Plateau ψ X Y M h n) :
    Far M {n} ∧ total X=3*h ∧ total Y=3*h := by
  have d : (Mᶜ : Finset I).card=3 := by
    rw [Finset.card_compl,m4,show Fintype.card I=7 by decide]
  obtain ⟨i,j,k,H,ij,ik,jk,tot⟩ := gaps d n
  obtain ⟨c,eq⟩ := p
  have a := eq i (by rw [H]; simp)
  have b := eq j (by rw [H]; simp)
  have e := eq k (by rw [H]; simp)
  have bal := first_balance hp w ij (a.trans b.symm)
  have u := third_balance hp w bal.1 (a.trans b.symm)
  have v := third_balance hp w bal.1 (a.trans e.symm)
  obtain ⟨sum,r,s,t⟩ := cubic_shell ij ik jk u v
  have mem : n ∈ M := by
    by_contra out
    have hit := Finset.mem_compl.mpr out
    rw [H] at hit
    simp only [Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with l|l|l
    · exact r (sub_eq_zero.mpr l)
    · exact s (sub_eq_zero.mpr l)
    · exact t (sub_eq_zero.mpr l)
  exact ⟨(far_at M n).mpr ⟨m4,mem,tot.mp sum⟩,bal⟩

private theorem turn (f : I → ℂ) (z : I) (a b c : I)
    (rat : (b=2*a ∧ c=4*a) ∨ (b=4*a ∧ c=2*a)) :
    f (a*(2*z))+(f (b*(2*z))+f (c*(2*z)))=
      f (a*z)+(f (b*z)+f (c*z)) := by
  have x : a*(2*z)=2*a*z := by ring
  have y : 2*a*(2*z)=4*a*z := by ring
  have w : 4*a*(2*z)=a*z := by
    rw [show 4*a*(2*z)=(4*2)*(a*z) by ring,show (4:I)*2=1 by decide,one_mul]
  rcases rat with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r,x,y,w] <;> ring

/-- Multiplication by two permutes the centered three-set. No
generator is chosen from a list of field or phase values. -/
theorem cyclic_part (f : I → ℂ) (z : I) (sz : T.card=3)
    (miss : h ∉ T) (bal : total T=3*h) :
    part f h (2*z) T=part f h z T := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp sz
  have aa : a ∉ ({b,c} : Finset I) := by simp [ab,ac]
  have bb : b ∉ ({c} : Finset I) := by simp [bc]
  have sa : a-h≠0 := sub_ne_zero.mpr (by intro e; apply miss; rw [← e]; simp)
  have sb : b-h≠0 := sub_ne_zero.mpr (by intro e; apply miss; rw [← e]; simp)
  have sc : c-h≠0 := sub_ne_zero.mpr (by intro e; apply miss; rw [← e]; simp)
  rw [total,Finset.sum_insert aa,Finset.sum_insert bb,Finset.sum_singleton] at bal
  have sum : (a-h)+(b-h)+(c-h)=0 := by linear_combination bal
  have rat := triple_ratio (i:=a-h) (j:=b-h) (k:=c-h)
    (fun e => ab (by linear_combination e)) (fun e => ac (by linear_combination e))
    (fun e => bc (by linear_combination e)) sa sb sc sum
  simp only [part,Finset.sum_insert aa,Finset.sum_insert bb,Finset.sum_singleton]
  exact turn f z _ _ _ rat

theorem plateau_center (hp : IsPrimitiveRoot ψ 7) (w : Twins X Y h)
    (m4 : M.card=4) :
    Plateau ψ X Y M h n ↔ Far M {n} ∧ total X=3*h ∧ total Y=3*h := by
  refine ⟨to_far hp w m4,?_⟩
  rintro ⟨far,cx,cy⟩
  obtain ⟨_,mem,center⟩ := (far_at M n).mp far
  have d : (Mᶜ : Finset I).card=3 := by
    rw [Finset.card_compl,m4,show Fintype.card I=7 by decide]
  obtain ⟨i,j,k,H,ij,ik,jk,tot⟩ := gaps d n
  have a : n-i≠0 := by
    intro e
    have bad : n ∈ Mᶜ := by rw [H,sub_eq_zero.mp e]; simp
    exact Finset.mem_compl.mp bad mem
  have b : n-j≠0 := by
    intro e
    have bad : n ∈ Mᶜ := by rw [H,sub_eq_zero.mp e]; simp
    exact Finset.mem_compl.mp bad mem
  have c : n-k≠0 := by
    intro e
    have bad : n ∈ Mᶜ := by rw [H,sub_eq_zero.mp e]; simp
    exact Finset.mem_compl.mp bad mem
  have rot (z : I) : skew (wave ψ) h (2*z) X Y=skew (wave ψ) h z X Y := by
    rw [skew,skew,cyclic_part _ z w.x3 w.miss.1 cx,cyclic_part _ z w.y3 w.miss.2 cy]
  have rot4 (z : I) : skew (wave ψ) h (4*z) X Y=skew (wave ψ) h z X Y := by
    rw [show 4*z=2*(2*z) by ring,rot,rot]
  refine ⟨skew (wave ψ) h (n-i) X Y,?_⟩
  intro l hl
  rw [H] at hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases triple_ratio ij ik jk a b c (tot.mpr center) with ⟨u,v⟩|⟨u,v⟩
  · rcases hl with rfl|rfl|rfl
    · rfl
    · rw [u,rot]
    · rw [v,rot4]
  · rcases hl with rfl|rfl|rfl
    · rfl
    · rw [u,rot4]
    · rw [v,rot]

end RF.T41.Fourteen.Rows.Five
