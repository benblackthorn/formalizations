module

public import RFT41C14FourRank

public section

/- Double incidence for a fixed dyad total. The shift by n in the pointed inverse is literal
insertion of a new marked key, not a choice of one of the two antipodal orientations. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open scoped Classical

/-- Integer indicator of the proposition. -/
@[expose] def tag (p : Prop) : ℤ := if p then 1 else 0

theorem same_tag {p q : Prop} (h : p ↔ q) : tag p = tag q := by rw [propext h]

theorem tag_and (p q : Prop) : tag (p ∧ q) = tag p * tag q := by
  by_cases h : p <;> simp [tag,h]

theorem tag_index {α : Type} [Fintype α] (x : α) (p : Prop) :
    (∑ y : α, tag (p ∧ y=x))=tag p := by
  rw [Finset.sum_eq_single x]
  · simp [tag]
  · intro y _ ne
    simp [tag,ne]
  · simp

/-- Two-sided inverse only on the indicated carriers. -/
theorem tag_bijection {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) (f : α → β) (g : β → α)
    (fw : ∀ a, P a → Q (f a) ∧ g (f a)=a) (bw : ∀ b, Q b → P (g b) ∧ f (g b)=b) :
    (∑ a, tag (P a)) = ∑ b, tag (Q b) := by
  calc
    _ = ∑ a, ∑ b, tag (P a ∧ b=f a) :=
      Finset.sum_congr rfl (fun a _ => (tag_index (f a) (P a)).symm)
    _ = ∑ b, ∑ a, tag (Q b ∧ a=g b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => same_tag ?_
      constructor
      · rintro ⟨h,rfl⟩
        exact ⟨(fw a h).1,(fw a h).2.symm⟩
      · rintro ⟨h,rfl⟩
        exact ⟨(bw b h).1,(bw b h).2.symm⟩
    _ = _ := Finset.sum_congr rfl (fun b _ => tag_index (g b) (Q b))

theorem tag_mem {α : Type} [Fintype α] [DecidableEq α] (X : Finset α) :
    (∑ a : α, tag (a ∈ X))=(X.card : ℤ) := by
  calc
    _ = ∑ _a ∈ X, (1:ℤ) := by
      have eq (a : α) : tag (a ∈ X) = if a ∈ X then 1 else 0 := by
        by_cases h : a ∈ X <;> simp [tag,h]
      simp_rw [eq]
      have filt : Finset.univ.filter (fun a : α => a ∈ X)=X := by ext i; simp
      rw [← Finset.sum_filter,filt]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]

theorem size_sum (k : ℕ) :
    (∑ X : Finset I, tag (X.card=k))=((7 : ℕ).choose k : ℤ) := by
  have eq (X : Finset I) : tag (X.card=k)=tag (X ∈ Finset.powersetCard k Finset.univ) := by
    exact same_tag (by simp [Finset.mem_powersetCard])
  simp_rw [eq]
  rw [tag_mem,Finset.card_powersetCard,Finset.card_univ,show Fintype.card I=7 by decide]

private theorem dyad_index (d i : I) (T : Finset I) :
    i ∈ T ∧ T.card=2 ∧ total T=d ↔ i≠d-i ∧ T={i,d-i} := by
  constructor
  · rintro ⟨hi,sz,tot⟩
    obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp sz
    rw [pair_total ab rfl] at tot
    rw [← tot]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h
    · rw [h,show a+b-a=b by ring]
      exact ⟨ab,rfl⟩
    · rw [h,show a+b-b=a by ring]
      refine ⟨ab.symm,?_⟩
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
  · rintro ⟨ne,rfl⟩
    refine ⟨by simp,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [ne]),Finset.card_singleton]
    · rw [pair_total ne rfl]
      ring

private theorem permitted (d : I) : (∑ i : I, tag (i≠d-i))=6 := by
  have f (i : I) : i=d-i ↔ i=4*d := by
    have two : 4*(2*i)=i := by rw [← mul_assoc,show (4:I)*2=1 by decide,one_mul]
    constructor
    · intro h
      calc
        i = 4*(2*i) := two.symm
        _ = 4*d := by linear_combination 4*h
    · intro h
      have u : 2*(4*d)=d := by rw [← mul_assoc,show (2:I)*4=1 by decide,one_mul]
      linear_combination 2*h + u
  have e (i : I) : tag (i≠d-i) = 1 - tag (True ∧ i=4*d) := by
    unfold tag
    by_cases h : i=d-i
    · have n : ¬ i≠d-i := fun no => no h
      rw [ite_eq_right n,ite_eq_left (show True ∧ i=4*d from ⟨trivial,(f i).mp h⟩)]
      ring
    · have a : ¬ (True ∧ i=4*d) := fun p => h ((f i).mpr p.2)
      rw [ite_eq_left (show i≠d-i from h),ite_eq_right a]
      ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,tag_index,Finset.sum_const,Finset.card_univ,
      show Fintype.card I=7 by decide,nsmul_eq_mul]
  norm_num [tag]

/-- Count the six pointed choices with total d; each unordered dyad
is counted twice, once at either distinct key. -/
theorem dyad_count (d : I) : (∑ T : Finset I, tag (T.card=2 ∧ total T=d))=3 := by
  have two (T : Finset I) :
      tag (T.card=2 ∧ total T=d) * 2 =
        ∑ i : I, tag (i≠d-i ∧ T={i,d-i}) := by
    calc
      _ = ∑ i : I, tag (i ∈ T ∧ T.card=2 ∧ total T=d) := by
        simp_rw [tag_and (q := T.card=2 ∧ total T=d)]
        rw [← Finset.sum_mul,tag_mem]
        by_cases h : T.card=2 ∧ total T=d
        · rw [h.1]
          ring
        · rw [show tag (T.card=2 ∧ total T=d)=0 by simp [tag,h]]
          ring
      _ = _ := Finset.sum_congr rfl fun i _ => same_tag (dyad_index d i T)
  have h : (∑ T : Finset I, tag (T.card=2 ∧ total T=d)) * 2 = 6 := by
    rw [Finset.sum_mul]
    simp_rw [two]
    rw [Finset.sum_comm]
    simp_rw [tag_index]
    exact permitted d
  omega

/-- Erasing the marked key leaves a unique dyad with total 2n.
Conversely such a dyad cannot already contain n. -/
theorem marked_at (n : I) : (∑ M : Finset I, tag (Marked M {n}))=3 := by
  rw [← dyad_count (2*n)]
  apply tag_bijection (fun M => Marked M {n}) (fun T => T.card=2 ∧ total T=2*n)
    (fun M => M.erase n) (fun T => insert n T)
  · intro M h
    obtain ⟨sz,mem,eq⟩ := (at_singleton M n).mp h
    have e : total M = n+total (M.erase n) := by
      unfold total
      exact (congrArg (fun T : Finset I => ∑ i ∈ T, i) (Finset.insert_erase mem)).symm.trans
        (Finset.sum_insert (by simp))
    refine ⟨⟨by rw [Finset.card_erase_of_mem mem,sz],?_⟩,Finset.insert_erase mem⟩
    linear_combination eq - e
  · rintro T ⟨sz,tot⟩
    have ne : n ∉ T := by
      intro a
      have bad := ((dyad_index (2*n) n T).mp ⟨a,sz,tot⟩).1
      exact bad (by ring)
    have add : total (insert n T) = n + total T := Finset.sum_insert ne
    refine ⟨(at_singleton _ _).mpr ⟨?_,by simp,?_⟩,Finset.erase_insert ne⟩
    · rw [Finset.card_insert_of_notMem ne,sz]
    · rw [add,tot]
      ring

theorem pointed_count : (∑ M : Finset I, ∑ N : Finset I, tag (Marked M N))=21 := by
  have unique (M : Finset I) : (∑ N : Finset I, tag (Marked M N)) =
      ∑ n : I, tag (Marked M {n}) := by
    apply tag_bijection (Marked M) (fun n => Marked M {n}) total (fun n => {n})
    · intro N h
      obtain ⟨n,rfl⟩ := singleton h.2.1
      simpa [total] using h
    · intro n h
      exact ⟨h,by simp [total]⟩
  simp_rw [unique]
  rw [Finset.sum_comm]
  simp_rw [marked_at]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card I=7 by decide,nsmul_eq_mul]
  norm_num

end RF.T41.Fourteen.Rows.Four
