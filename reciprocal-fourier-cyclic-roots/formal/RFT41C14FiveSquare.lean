module

public import RFT41C14FiveConverse

public section

/- Exact occupied-key disjoint exception in width five. The displacement h is signed, not a
choice of orientation on a dyad. The marked column n belongs to the quartet and is the mean of
its *missing* triple, not a fourth point added at will. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four

variable {q : ℂ} {X Y P M N H : Finset I} {a b i j k n m h u v : I}

/-- Symmetric holes with the marked pair at the centre and three steps away. -/
@[expose] def GoodRows (H Y : Finset I) : Prop :=
  ∃ m h : I, h≠0 ∧ H={m-h,m+h} ∧ Y={m,m+3*h}

/-- A four-set containing the singleton whose triple equals the complement sum. -/
@[expose] def Far (M N : Finset I) : Prop :=
  M.card=4 ∧ N.card=1 ∧ N ⊆ M ∧ total Mᶜ=3*total N

theorem far_at (M : Finset I) (n : I) :
    Far M {n} ↔ M.card=4 ∧ n ∈ M ∧ total Mᶜ=3*n := by
  simp [Far,total]

private theorem mark_sum (fr : Frame P M a b i j k) (n : I) :
    (n-i)+(n-j)+(n-k)=0 ↔ total Mᶜ=3*n := by
  have ijk : i ∉ ({j,k} : Finset I) := by simp [fr.ij,fr.ik]
  have jk : j ∉ ({k} : Finset I) := by simp [fr.jk]
  rw [total,fr.missing,Finset.sum_insert ijk,Finset.sum_insert jk,Finset.sum_singleton]
  constructor <;> intro e <;> linear_combination -e

private theorem shift_frame (fr : Frame P M a b i j k) (hn : n ∈ M) :
    n-i≠n-j ∧ n-i≠n-k ∧ n-j≠n-k ∧ n-i≠0 ∧ n-j≠0 ∧ n-k≠0 := by
  have miss : n ∉ ({i,j,k} : Finset I) := by
    rw [← fr.missing]; simpa using hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  exact ⟨fun e => fr.ij (by linear_combination -e),
    fun e => fr.ik (by linear_combination -e),fun e => fr.jk (by linear_combination -e),
    sub_ne_zero.mpr miss.1,sub_ne_zero.mpr miss.2.1,sub_ne_zero.mpr miss.2.2⟩

private theorem hole_data (ab : a≠b) :
    ∃ m h : I, h≠0 ∧ a=m-h ∧ b=m+h := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have two : (2:I)≠0 := by decide
  refine ⟨(a+b)/2,(b-a)/2,div_ne_zero (sub_ne_zero.mpr ab.symm) two,?_,?_⟩
  · have x := div_mul_cancel₀ (a+b) two
    have y := div_mul_cancel₀ (b-a) two
    apply mul_right_cancel₀ two
    linear_combination y-x
  · have x := div_mul_cancel₀ (a+b) two
    have y := div_mul_cancel₀ (b-a) two
    apply mul_right_cancel₀ two
    linear_combination -y-x

private theorem orient (nz : h≠0) (holes : H={m-h,m+h})
    (short : Y={m+h*u,m+h*v}) (o : Offset u v) : GoodRows H Y := by
  rcases o with ⟨a,b|b⟩|⟨a,b|b⟩
  · refine ⟨m,h,nz,holes,?_⟩
    rw [short,a,b,mul_zero,add_zero,mul_comm h]
  · refine ⟨m,-h,neg_ne_zero.mpr nz,?_,?_⟩
    · rw [holes,sub_neg_eq_add,← sub_eq_add_neg]
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]
    · rw [short,a,b,mul_zero,add_zero,show h*(-3)=3*(-h) by ring]
  · refine ⟨m,h,nz,holes,?_⟩
    rw [short,a,b,mul_zero,add_zero,mul_comm h]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]
  · refine ⟨m,-h,neg_ne_zero.mpr nz,?_,?_⟩
    · rw [holes,sub_neg_eq_add,← sub_eq_add_neg]
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]
    · rw [short,a,b,mul_zero,add_zero,show h*(-3)=3*(-h) by ring]
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]

theorem square_iff (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y2 : Y.card=2) (m4 : M.card=4) (n1 : N.card=1)
    (sep : Disjoint X Y) :
    Signed (-q) X Y M N ↔ GoodRows (X ∪ Y)ᶜ Y ∧ Far M N := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have size : (X ∪ Y).card=5 := by rw [Finset.card_union_of_disjoint sep,x3,y2]
  obtain ⟨a,b,i,j,k,fr⟩ := get_frame size m4
  obtain ⟨n,rfl⟩ := singleton n1
  rw [far_at]
  constructor
  · intro rel
    obtain ⟨y,z,yz,yzY⟩ := Finset.card_eq_two.mp y2
    obtain ⟨hn,e⟩ := (border_iff hq sep x3 m4 yz yzY fr n).mp rel
    obtain ⟨ij,ik,jk,_,_,_⟩ := shift_frame fr hn
    obtain ⟨m,h,nz,ha,hb⟩ := hole_data fr.ab
    have holes := fr.holes
    rw [ha,hb] at holes
    let u := (y-m)/h
    let v := (z-m)/h
    have hy : y=m+h*u := by
      have x : u*h=y-m := div_mul_cancel₀ _ nz
      linear_combination -x
    have hz : z=m+h*v := by
      have x : v*h=z-m := div_mul_cancel₀ _ nz
      linear_combination -x
    have no : y ∉ ({m-h,m+h}:Finset I) := by
      rw [← holes]
      have key : y ∈ X ∪ Y := Finset.mem_union.mpr (.inr (by rw [yzY]; simp))
      exact fun e => Finset.mem_compl.mp e key
    have pos : u≠1 := by intro a; apply no; rw [hy,a,mul_one]; simp
    have neg : u≠ -1 := by
      intro a
      apply no
      rw [hy,a,show m+h*(-1)=m-h by ring]
      simp
    rw [ha,hb,hy,hz] at e
    obtain ⟨o,s⟩ := shell_necessary (seven_root hq) ij ik jk nz pos neg e
    rw [hy,hz] at yzY
    exact ⟨orient nz holes yzY o,m4,hn,(mark_sum fr n).mp s⟩
  · rintro ⟨⟨m,h,nz,holes,short⟩,_,hn,center⟩
    have ab : m-h≠m+h := by
      intro e
      exact (mul_ne_zero (by decide : (2:I)≠0) nz) (by linear_combination -e)
    have yz : m≠m+3*h := by
      intro e
      exact (mul_ne_zero (by decide : (3:I)≠0) nz) (by linear_combination -e)
    have fixed : Frame (X ∪ Y) M (m-h) (m+h) i j k :=
      ⟨ab,fr.ij,fr.ik,fr.jk,holes,fr.missing⟩
    apply (border_iff hq sep x3 m4 yz short fixed n).mpr
    obtain ⟨ij,ik,jk,i0,j0,k0⟩ := shift_frame fixed hn
    refine ⟨hn,?_⟩
    have e := shell_sufficient (wave (-q)) m h ij ik jk i0 j0 k0
      ((mark_sum fixed n).mpr center) (u:=0) (v:=3) (Or.inl ⟨rfl,Or.inl rfl⟩)
    simpa only [mul_zero,add_zero,mul_comm h (3:I)] using e

end RF.T41.Fourteen.Rows.Five
