module

import Cyc22SevenGauss
public import Cyc22BandEightConstantRowsShore

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne (fifth_sign)

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (pair_size Row Pairs)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (opp)

private theorem ordered_pair (p : Pairs) :
    ∃ t : K × K, t.1 ≠ t.2 ∧ p.val = {t.1,t.2} := by
  obtain ⟨a,b,h,e⟩ := Finset.card_eq_two.mp (pair_size p)
  exact ⟨(a,b),h,e⟩

/-- Choose an order on the two original keys for indexing the five masks.
Changing that order permutes the masks within each of the two classes. -/
def ends (p : Pairs) : K × K := Classical.choose (ordered_pair p)

private theorem ends_spec (p : Pairs) :
    (ends p).1 ≠ (ends p).2 ∧ p.val = {(ends p).1,(ends p).2} := by
  exact Classical.choose_spec (ordered_pair p)

/-- One doubled key. The other key is on the indicated level. -/
def oneMask (a b : K) (i : Fin 2) : Finset K :=
  if i = 0 then level a ((b-a)^5) else level b ((a-b)^5)

/-- Both keys double if neither lies on the level, or if their powers oppose. -/
def twoMask (a b : K) (i : Fin 3) : Finset K :=
  if i = 0 then level a (-(b-a)^5) else
  if i = 1 then level b (-(a-b)^5) else across a b

/-- First omission mask evaluated at the ordered endpoints. -/
def one (p : Pairs) := oneMask (ends p).1 (ends p).2
/-- Second omission mask evaluated at the ordered endpoints. -/
def two (p : Pairs) := twoMask (ends p).1 (ends p).2

private theorem difference_sign {a b : K} (h : a ≠ b) :
    (b-a)^5 = 1 ∨ (b-a)^5 = -1 := by
  exact fifth_sign _ (sub_ne_zero.mpr h.symm)

private theorem sign_neg {s : K} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl|rfl <;> simp

private theorem one_size (p : Pairs) (i : Fin 2) : (one p i).card = 5 := by
  have h := (ends_spec p).1
  unfold one oneMask
  split
  · exact level_size _ (difference_sign h)
  · exact level_size _ (difference_sign h.symm)

private theorem two_size (p : Pairs) (i : Fin 3) : (two p i).card = 5 := by
  have h := (ends_spec p).1
  unfold two twoMask
  split
  · exact level_size _ (sign_neg (difference_sign h))
  split
  · exact level_size _ (sign_neg (difference_sign h.symm))
  have e : ∀ a b : K, a ≠ b → (across a b).card = 5 := by decide +kernel
  exact e _ _ h

private theorem one_inj (p : Pairs) : Function.Injective (one p) := by
  have e : ∀ a b : K, a ≠ b → ∀ i j : Fin 2, oneMask a b i = oneMask a b j → i = j := by
    decide +kernel
  exact fun _ _ he => e _ _ (ends_spec p).1 _ _ he

private theorem two_inj (p : Pairs) : Function.Injective (two p) := by
  have e : ∀ a b : K, a ≠ b → ∀ i j : Fin 3, twoMask a b i = twoMask a b j → i = j := by
    decide +kernel
  exact fun _ _ he => e _ _ (ends_spec p).1 _ _ he

private theorem one_inter (p : Pairs) (i : Fin 2) :
    (one p i)ᶜ ∩ p.val = {if i = 0 then (ends p).1 else (ends p).2} := by
  have e : ∀ a b : K, a ≠ b → ∀ j : Fin 2,
      (oneMask a b j)ᶜ ∩ {a,b} = {if j = 0 then a else b} := by decide +kernel
  rw [(ends_spec p).2]
  exact e _ _ (ends_spec p).1 i

private theorem two_inter (p : Pairs) (i : Fin 3) :
    (two p i)ᶜ ∩ p.val = p.val := by
  have e : ∀ a b : K, a ≠ b → ∀ j : Fin 3,
      (twoMask a b j)ᶜ ∩ {a,b} = {a,b} := by decide +kernel
  rw [(ends_spec p).2]
  exact e _ _ (ends_spec p).1 i

private theorem allow_one (p : Pairs) (i : Fin 2) : Allowed p (one p i) := by
  obtain ⟨h,hp⟩ := ends_spec p
  unfold one oneMask
  split
  · exact ⟨_,_,h,hp,Or.inl ⟨_,difference_sign h,rfl⟩⟩
  · exact ⟨_,_,h.symm,hp.trans (Finset.pair_comm _ _),Or.inl ⟨_,difference_sign h.symm,rfl⟩⟩

private theorem allow_two (p : Pairs) (i : Fin 3) : Allowed p (two p i) := by
  obtain ⟨h,hp⟩ := ends_spec p
  unfold two twoMask
  split
  · exact ⟨_,_,h,hp,Or.inl ⟨_,sign_neg (difference_sign h),rfl⟩⟩
  split
  · exact ⟨_,_,h.symm,hp.trans (Finset.pair_comm _ _),
      Or.inl ⟨_,sign_neg (difference_sign h.symm),rfl⟩⟩
  · exact ⟨_,_,h,hp,Or.inr rfl⟩

private theorem allowed_iff {p : Pairs} {Z : Finset K} :
    Allowed p Z ↔ (∃ i, Z = one p i) ∨ (∃ i, Z = two p i) := by
  constructor
  · rintro ⟨a,b,h,hp,hz⟩
    obtain ⟨ne,he⟩ := ends_spec p
    have ha : a ∈ p.val := by simp [hp]
    have hb : b ∈ p.val := by simp [hp]
    rw [he,Finset.mem_insert,Finset.mem_singleton] at ha hb
    have cover : a = (ends p).1 ∧ b = (ends p).2 ∨
        a = (ends p).2 ∧ b = (ends p).1 := by
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact (h (ha.trans hb.symm)).elim
      · exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ⟨ha,hb⟩
      · exact (h (ha.trans hb.symm)).elim
    have signs (s t : K) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
        s = t ∨ s = -t := by
      rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp
    rcases cover with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases hz with ⟨s,hs,rfl⟩|rfl
      · rcases signs _ _ hs (difference_sign ne) with rfl|rfl
        · exact Or.inl ⟨0,rfl⟩
        · exact Or.inr ⟨0,rfl⟩
      · exact Or.inr ⟨2,rfl⟩
    · rcases hz with ⟨s,hs,rfl⟩|rfl
      · rcases signs _ _ hs (difference_sign ne.symm) with rfl|rfl
        · exact Or.inl ⟨1,rfl⟩
        · exact Or.inr ⟨1,rfl⟩
      · refine Or.inr ⟨2,?_⟩
        change across (ends p).2 (ends p).1 = across (ends p).1 (ends p).2
        ext x
        rw [across_iff,across_iff]
        constructor <;> intro e <;> rw [e,neg_neg]
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact allow_one _ _
    · exact allow_two _ _

/-- Row shell using the first omission rule. -/
@[expose] def rowOne (s : Row × Fin 2) : Shore := shell s.1 (one s.1.2 s.2)

/-- Row shell using the second omission rule. -/
@[expose] def rowTwo (s : Row × Fin 3) : Shore := shell s.1 (two s.1.2 s.2)

theorem rowOne_inj : Function.Injective rowOne := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  change shell r (one r.2 i) = shell s (one s.2 j) at h
  obtain ⟨rfl,he⟩ := shell_injective (one_size r.2 i) h
  rw [one_inj _ he]

theorem rowTwo_inj : Function.Injective rowTwo := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  change shell r (two r.2 i) = shell s (two s.2 j) at h
  obtain ⟨rfl,he⟩ := shell_injective (two_size r.2 i) h
  rw [two_inj _ he]

theorem rowOne_spec (s : Row × Fin 2) :
    (rowOne s).card = 8 ∧ majority (rowOne s) = 6 ∧ doubles (rowOne s) = 1 := by
  have h := shell_read s.1 (one_size s.1.2 s.2)
  rw [one_inter,Finset.card_singleton] at h
  exact h

theorem rowTwo_spec (s : Row × Fin 3) :
    (rowTwo s).card = 8 ∧ majority (rowTwo s) = 6 ∧ doubles (rowTwo s) = 2 := by
  have h := shell_read s.1 (two_size s.1.2 s.2)
  rw [two_inter,pair_size] at h
  exact h

/-- Image of all parameters under the first shell rule. -/
@[expose] def rowsOne : Finset Shore := Finset.univ.image rowOne
/-- Image of all parameters under the second shell rule. -/
@[expose] def rowsTwo : Finset Shore := Finset.univ.image rowTwo
/-- Combined row family for the constant column reduction. -/
@[expose] def rows : Finset Shore := rowsOne ∪ rowsTwo

private theorem in_rows {A : Type} [Fintype A] (f : A → Shore) (U : Shore) :
    U ∈ Finset.univ.image f ↔ ∃ s, f s = U := by
  simp

theorem mem_rows {U : Shore} :
    U ∈ rows ↔ ∃ r : Row, keys U (opp r.1) = r.2.val ∧ Allowed r.2 (keys U r.1)ᶜ := by
  rw [rows,Finset.mem_union,rowsOne,rowsTwo,in_rows,in_rows]
  constructor
  · rintro (⟨⟨r,i⟩,rfl⟩ | ⟨⟨r,i⟩,rfl⟩)
    · refine ⟨r,shell_short r (one r.2 i),?_⟩
      change Allowed r.2 (keys (shell r (one r.2 i)) r.1)ᶜ
      rw [shell_long,compl_compl]
      exact allow_one _ _
    · refine ⟨r,shell_short r (two r.2 i),?_⟩
      change Allowed r.2 (keys (shell r (two r.2 i)) r.1)ᶜ
      rw [shell_long,compl_compl]
      exact allow_two _ _
  · rintro ⟨r,hr,hz⟩
    have h := shell_restore (r := r) hr
    rcases allowed_iff.mp hz with ⟨i,e⟩ | ⟨i,e⟩
    · rw [e] at h
      exact Or.inl ⟨(r,i),h⟩
    · rw [e] at h
      exact Or.inr ⟨(r,i),h⟩

attribute [local irreducible] rowsOne rowsTwo

theorem rowsOne_spec {U : Shore} (hu : U ∈ rowsOne) :
    U.card = 8 ∧ majority U = 6 ∧ doubles U = 1 := by
  rw [rowsOne,in_rows] at hu
  obtain ⟨s,rfl⟩ := hu
  exact rowOne_spec s

theorem rowsTwo_spec {U : Shore} (hu : U ∈ rowsTwo) :
    U.card = 8 ∧ majority U = 6 ∧ doubles U = 2 := by
  rw [rowsTwo,in_rows] at hu
  obtain ⟨s,rfl⟩ := hu
  exact rowTwo_spec s

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

end
