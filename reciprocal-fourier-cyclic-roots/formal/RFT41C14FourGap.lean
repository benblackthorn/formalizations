module

public import RFT41C14FourSigned

public section

/- The global mod-two argument is used only when the row key dyads are disjoint and a fourth,
new column key occurs. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT

variable {ψ q : ℂ} {X Y M : Finset I} {n : I}

/-- Prime-shore injectivity on the same wave -q follows by putting
both key-sets on literal even labels. -/
theorem prime_force (hq : IsPrimitiveRoot q 14) {P : Finset I}
    (room : P.card ≤ M.card) (f : I → ℂ)
    (van : ∀ t ∈ M, rowSum (-q) P f t=0) : ∀ i ∈ P, f i=0 := by
  let U := glue false P ∅
  let V := glue false M ∅
  have same : width U false = U.card := by
    unfold U
    rw [← keys_card,glue_bit,glue_sum,Finset.card_empty,Nat.add_zero]
  have big : U.card ≤ width V false := by
    unfold U V
    rw [← keys_card,glue_bit,glue_sum,Finset.card_empty,Nat.add_zero]
    exact room
  have rank := one_layer_rank hq U V false false same big
  intro i hi
  by_contra ne
  have drop : actual q (U,V)<U.card := by
    rw [signed_iff hq U V false]
    unfold U V
    rw [glue_bit,show keys (glue false P ∅) true = ∅ from glue_other false P ∅,
      glue_bit,glue_other]
    refine ⟨f,fun _ => 0,Or.inl ⟨i,hi,ne⟩,?_,?_⟩
    · intro t ht
      rw [van t ht]
      simp [rowSum]
    · simp
  exact (not_lt_of_ge rank) drop

theorem two_sum {a b : I} (ab : a ≠ b) (Xab : X={a,b}) (ψ : ℂ)
    (f : I → ℂ) (t : I) :
    rowSum ψ X f t = f a*wave ψ (a*t)+f b*wave ψ (b*t) := by
  rw [rowSum,Xab,Finset.sum_insert (by simp [ab]),Finset.sum_singleton]

private theorem neg_sum (ψ : ℂ) (X : Finset I) (f : I → ℂ) (t : I) :
    rowSum ψ X (fun i => -f i) t = -rowSum ψ X f t := by
  simp only [rowSum,neg_mul,Finset.sum_neg_distrib]

theorem identical (hp : IsPrimitiveRoot ψ 7) (x2 : X.card=2) (M : Finset I) (n : I) :
    Signed ψ X X M {n} := by
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp x2
  let f := fun i : I => if i=a then wave ψ (b*n) else -wave ψ (a*n)
  have zero : rowSum ψ X f n=0 := by
    rw [two_sum ab e]
    simp [f,ab.symm]
    ring
  refine ⟨f,fun i => -f i,Or.inl ⟨a,by simp [e],by simpa [f] using wave_ne hp (b*n)⟩,?_,?_⟩
  · intro t _
    rw [neg_sum,add_neg_cancel]
  · intro t ht
    rw [Finset.mem_singleton.mp ht,neg_sum,zero]
    ring

/-- Restrict f to X and extend by zero outside X. -/
@[expose] def fill (X : Finset I) (f : I → ℂ) (i : I) :=
  if i ∈ X then f i else 0

private def carry (X Y : Finset I) (f g : I → ℂ) (i : I) :=
  fill X f i + fill Y g i

private theorem carry_sum (ψ : ℂ) (X Y : Finset I) (f g : I → ℂ) (t : I) :
    rowSum ψ (X ∪ Y) (carry X Y f g) t = rowSum ψ X f t + rowSum ψ Y g t := by
  have expand (T : Finset I) (a : I → ℂ) (h : T ⊆ X ∪ Y) :
      rowSum ψ (X ∪ Y) (fill T a) t = rowSum ψ T a t := by
    calc
      _ = rowSum ψ T (fill T a) t := by
        symm
        exact Finset.sum_subset h (by intro i _ hi; simp [fill,hi])
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [fill,hi]
  rw [← expand X f (fun _ h => Finset.mem_union.mpr (Or.inl h)),
      ← expand Y g (fun _ h => Finset.mem_union.mpr (Or.inr h))]
  simp only [rowSum,carry,add_mul,Finset.sum_add_distrib]

private theorem support_from_zero (hp : IsPrimitiveRoot ψ 7) {f : I → ℂ}
    (x2 : X.card=2) (hz : rowSum ψ X f n=0) (live : ∃ i ∈ X, f i≠0) :
    ∀ i ∈ X, f i≠0 := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp x2
  rw [two_sum ab rfl] at hz
  have bad (h : f a=0) (k : f b=0) : False := by
    obtain ⟨i,hi,ne⟩ := live
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ne h
    · exact ne k
  intro i hi no
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · rw [no,zero_mul,zero_add] at hz
    exact bad no ((mul_eq_zero.mp hz).resolve_right (wave_ne hp _))
  · rw [no,zero_mul,add_zero] at hz
    exact bad ((mul_eq_zero.mp hz).resolve_right (wave_ne hp _)) no

private theorem canceled (hp : IsPrimitiveRoot ψ 7) (x2 : X.card=2) (y2 : Y.card=2)
    {f g : I → ℂ} (live : (∃ i ∈ X, f i≠0) ∨ (∃ i ∈ Y, g i≠0))
    (short : rowSum ψ X f n - rowSum ψ Y g n=0)
    (all : ∀ i ∈ X ∪ Y, carry X Y f g i=0) : X=Y := by
  have long : rowSum ψ X f n + rowSum ψ Y g n=0 := by
    rw [← carry_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [all i hi,zero_mul]
  have fx : rowSum ψ X f n=0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    linear_combination long + short
  have gy : rowSum ψ Y g n=0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    linear_combination long - short
  have xgo (i : I) (hi : i ∈ X) (ni : f i≠0) : i ∈ Y ∧ g i≠0 := by
    have z := all i (Finset.mem_union.mpr (Or.inl hi))
    by_cases yi : i ∈ Y
    · refine ⟨yi,fun e => ni ?_⟩
      simpa [carry,fill,hi,yi,e] using z
    · exact (ni (by simpa [carry,fill,hi,yi] using z)).elim
  have ygo (i : I) (hi : i ∈ Y) (ni : g i≠0) : i ∈ X ∧ f i≠0 := by
    have z := all i (Finset.mem_union.mpr (Or.inr hi))
    by_cases xi : i ∈ X
    · refine ⟨xi,fun e => ni ?_⟩
      simpa [carry,fill,hi,xi,e] using z
    · exact (ni (by simpa [carry,fill,hi,xi] using z)).elim
  have both : (∃ i ∈ X, f i≠0) ∧ (∃ i ∈ Y, g i≠0) := by
    rcases live with ⟨i,hi,ne⟩ | ⟨i,hi,ne⟩
    · exact ⟨⟨i,hi,ne⟩,⟨i,xgo i hi ne⟩⟩
    · exact ⟨⟨i,ygo i hi ne⟩,⟨i,hi,ne⟩⟩
  ext i
  exact ⟨fun hi => (xgo i hi (support_from_zero hp x2 fx both.1 i hi)).1,
    fun hi => (ygo i hi (support_from_zero hp y2 gy both.2 i hi)).1⟩

/-- A different dyad has to be disjoint and the singleton has to be
on the long triple. The conclusion covers all k ≥ 3, not only squares. -/
theorem signed_gap (hq : IsPrimitiveRoot q 14) (x2 : X.card=2) (y2 : Y.card=2)
    (m3 : 3 ≤ M.card) (ne : X≠Y) (rel : Signed (-q) X Y M {n}) :
    Disjoint X Y ∧ M.card=3 ∧ n ∈ M := by
  obtain ⟨f,g,nz,long,short⟩ := rel
  have eq := short n (Finset.mem_singleton_self n)
  have van (t : I) (ht : t ∈ M) : rowSum (-q) (X ∪ Y) (carry X Y f g) t=0 := by
    rw [carry_sum,long t ht]
  have no : ¬ (∀ i ∈ X ∪ Y, carry X Y f g i=0) :=
    fun z => ne (canceled (seven_root hq) x2 y2 nz eq z)
  have size : M.card < (X ∪ Y).card := by
    by_contra! room
    exact no (prime_force hq room _ van)
  have h := Finset.card_union_add_card_inter X Y
  have p4 : (X ∪ Y).card=4 := by omega
  have k3 : M.card=3 := by omega
  have sep : Disjoint X Y := by
    have emp : X ∩ Y = ∅ := Finset.card_eq_zero.mp (by omega)
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have z := Finset.mem_inter.mpr ⟨hi,hj⟩
    rw [emp] at z
    exact Finset.notMem_empty i z
  refine ⟨sep,k3,?_⟩
  by_contra out
  let ε := fun i : I => if i ∈ X then (1:ℂ) else -1
  have sign (i : I) : ε i=1 ∨ ε i= -1 := by by_cases hi : i ∈ X <;> simp [ε,hi]
  have fn : (fun i => ε i * carry X Y f g i) = carry X Y f (fun i => -g i) := by
    funext i
    by_cases hi : i ∈ X
    · have hy : i ∉ Y := fun hy => Finset.disjoint_left.mp sep hi hy
      simp [ε,carry,fill,hi,hy]
    · by_cases hy : i ∈ Y <;> simp [ε,carry,fill,hi,hy]
  apply no
  apply outside_four (seven_root hq) p4 k3 out _ ε sign van
  rw [fn,carry_sum,neg_sum,← sub_eq_add_neg]
  exact eq

end RF.T41.Fourteen.Rows.Four
