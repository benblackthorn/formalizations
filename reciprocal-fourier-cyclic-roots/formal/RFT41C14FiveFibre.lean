module

public import RFT41C14FiveRank

public section

/- An ordered signed displacement is recovered from the original labelled short dyad and the
long-row holes. The unordered orientation is never separately counted. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Rows.Four
open scoped Classical

/-- Pair of subsets of the seven residues. -/
abbrev KeyPair := Finset I × Finset I

/-- Two residues equally spaced around the centre. -/
@[expose] def holes (m h : I) : Finset I := {m-h,m+h}
/-- Centre and the point three steps from it. -/
def endPair (m h : I) : Finset I := {m,m+3*h}
/-- Pair formed by omitting the holes and endpoints and retaining the endpoint set. -/
def pairOf (v : I × I) : KeyPair :=
  ((holes v.1 v.2 ∪ endPair v.1 v.2)ᶜ,endPair v.1 v.2)
/-- Recover the two parameters from the complement and endpoint sums. -/
def readPair (p : KeyPair) : I × I :=
  (4*total (p.1 ∪ p.2)ᶜ,5*(total p.2-total (p.1 ∪ p.2)ᶜ))
/-- A triple and a pair satisfying the special configuration condition. -/
def Admissible (p : KeyPair) : Prop :=
  p.1.card=3 ∧ p.2.card=2 ∧ Special p.1 p.2

private theorem disjoint_holes (m h : I) (nz : h≠0) :
    Disjoint (holes m h) (endPair m h) := by
  have two := mul_ne_zero (by decide : (2:I)≠0) nz
  have four := mul_ne_zero (by decide : (4:I)≠0) nz
  refine Finset.disjoint_left.mpr ?_
  intro z p q
  simp only [holes,endPair,Finset.mem_insert,Finset.mem_singleton] at p q
  rcases p with a|a <;> rcases q with b|b
  · exact nz (by linear_combination a-b)
  · exact four (by linear_combination a-b)
  · exact nz (by linear_combination b-a)
  · exact two (by linear_combination a-b)

private theorem recover_holes (m h : I) (nz : h≠0) :
    ((pairOf (m,h)).1 ∪ (pairOf (m,h)).2)ᶜ=holes m h := by
  ext i
  have sep : i ∈ holes m h → i ∈ endPair m h → False :=
    fun a b => Finset.disjoint_left.mp (disjoint_holes m h nz) a b
  simp only [pairOf,Finset.mem_compl,Finset.mem_union]
  tauto

private theorem signs (m h : I) (nz : h≠0) : m-h≠m+h ∧ m≠m+3*h := by
  constructor
  · intro e
    exact (mul_ne_zero (by decide : (2:I)≠0) nz) (by linear_combination -e)
  · intro e
    exact (mul_ne_zero (by decide : (3:I)≠0) nz) (by linear_combination -e)

private theorem build (m h : I) (nz : h≠0) : Admissible (pairOf (m,h)) := by
  obtain ⟨a,b⟩ := signs m h nz
  have c : (holes m h).card=2 :=
    Finset.card_eq_two.mpr ⟨m-h,m+h,a,rfl⟩
  have d : (endPair m h).card=2 :=
    Finset.card_eq_two.mpr ⟨m,m+3*h,b,rfl⟩
  refine ⟨?_,d,?_,m,h,nz,recover_holes m h nz,rfl⟩
  · change ((holes m h ∪ endPair m h)ᶜ : Finset I).card=3
    rw [Finset.card_compl,Finset.card_union_of_disjoint (disjoint_holes m h nz),c,d,
      show Fintype.card I=7 by decide]
  · refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact (Finset.mem_compl.mp hi) (Finset.mem_union.mpr (.inr hj))

theorem read_pair (m h : I) (nz : h≠0) : readPair (pairOf (m,h))=(m,h) := by
  obtain ⟨a,b⟩ := signs m h nz
  rw [readPair,recover_holes m h nz]
  change (4*total (holes m h),5*(total (endPair m h)-total (holes m h)))=(m,h)
  rw [pair_total a (show holes m h={m-h,m+h} from rfl),
      pair_total b (show endPair m h={m,m+3*h} from rfl)]
  have inv (z : I) : 4*(2*z)=z := by rw [← mul_assoc,show (4:I)*2=1 by decide,one_mul]
  have inv' (z : I) : 5*(3*z)=z := by rw [← mul_assoc,show (5:I)*3=1 by decide,one_mul]
  apply Prod.ext
  · change 4*(m-h+(m+h))=m
    linear_combination inv m
  · change 5*(m+(m+3*h)-(m-h+(m+h)))=h
    linear_combination inv' h

private theorem invert (p : KeyPair) (ok : Admissible p) :
    (readPair p).2≠0 ∧ pairOf (readPair p)=p := by
  rcases p with ⟨X,Y⟩
  change X.card=3 ∧ Y.card=2 ∧ Special X Y at ok
  obtain ⟨_,_,sep,m,h,nz,missing,short⟩ := ok
  have H : (X ∪ Y)ᶜ=holes m h := missing
  have S : Y=endPair m h := short
  have P : pairOf (m,h)=(X,Y) := by
    apply Prod.ext
    · change (holes m h ∪ endPair m h)ᶜ=X
      rw [← H,← S]
      ext i
      have no : i ∈ X → i ∈ Y → False := fun x y => Finset.disjoint_left.mp sep x y
      simp only [Finset.mem_compl,Finset.mem_union]
      tauto
    · exact S.symm
  rw [← P,read_pair m h nz]
  exact ⟨nz,rfl⟩

theorem special_count :
    (∑ X : Finset I, ∑ Y : Finset I, tag (X.card=3 ∧ Y.card=2 ∧ Special X Y))=42 := by
  have b := tag_bijection Admissible (fun p : I × I => p.2≠0)
    readPair pairOf invert (by
      rintro ⟨m,h⟩ nz
      exact ⟨build m h nz,read_pair m h nz⟩)
  have six : (∑ h : I, tag (h≠0))=6 := by
    have E (h : I) : tag (h≠0)=tag (h ∈ (Finset.univ : Finset I).erase 0) :=
      same_tag (by simp)
    simp_rw [E]
    rw [tag_mem,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      show Fintype.card I=7 by decide]
    norm_num
  change (∑ p : Finset I × Finset I, tag (Admissible p)) = ∑ v : I × I, tag (v.2≠0) at b
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at b
  change (∑ X : Finset I, ∑ Y : Finset I, tag (X.card=3 ∧ Y.card=2 ∧ Special X Y))=
    ∑ _m : I, ∑ h : I, tag (h≠0) at b
  rw [b]
  simp_rw [six]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card I=7 by decide,nsmul_eq_mul]
  norm_num

theorem nested_count :
    (∑ X : Finset I, ∑ Y : Finset I, tag (X.card=3 ∧ Y.card=2 ∧ Y ⊆ X))=105 := by
  have one (X : Finset I) :
      (∑ Y : Finset I, tag (X.card=3 ∧ Y.card=2 ∧ Y ⊆ X)) = tag (X.card=3)*3 := by
    have cell (Y : Finset I) : tag (X.card=3 ∧ Y.card=2 ∧ Y ⊆ X) =
        tag (X.card=3)*tag (Y ∈ Finset.powersetCard 2 X) := by
      rw [← tag_and]
      exact same_tag (by simp only [Finset.mem_powersetCard]; tauto)
    simp_rw [cell]
    rw [← Finset.mul_sum,tag_mem,Finset.card_powersetCard]
    by_cases h : X.card=3
    · rw [h]; norm_num [Nat.choose]
    · simp [tag,h]
  simp_rw [one]
  rw [← Finset.sum_mul,size_sum]
  norm_num [Nat.choose]

end RF.T41.Fourteen.Rows.Five
