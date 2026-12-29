module

public import RFT41C14SevenDial

public section

/- The single-share arm has one admissible M per N. The disjoint-row arm has two. No radius sign
is counted. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem two_missing (M : Finset I) : M.card=5 ↔ (Mᶜ : Finset I).card=2 := by
  rw [Finset.card_compl,show Fintype.card I=7 by decide]
  omega

theorem long_index (l : Bool) (M N : Finset I) :
    M.card=5 ∧ N.card=2 ∧ LongArm l M N ↔ N.card=2 ∧ M=(spread l N)ᶜ := by
  constructor
  · rintro ⟨_,n,a,b,y,z,ab,miss,yz,short,m,w⟩
    have s := m.2.symm
    rw [pair_total ab miss,pair_total yz short] at s
    have p := miss.trans (spread_forced l yz short s w)
    exact ⟨n,by rw [← p,compl_compl]⟩
  · rintro ⟨n,c⟩
    obtain ⟨y,z,yz,short⟩ := Finset.card_eq_two.mp n
    obtain ⟨s,d⟩ := spread_data l yz short
    obtain ⟨ab,no⟩ := spread_clear l yz s d
    have miss : Mᶜ={spreadKey l N z,spreadKey l N y} := by
      rw [c,compl_compl,spread_pair l short]
    have m := (two_missing M).mpr (Finset.card_eq_two.mpr ⟨_,_,ab,miss⟩)
    refine ⟨m,n,_,_,y,z,ab,miss,yz,short,⟨(clear_iff miss short).mp no,?_⟩,
      (dial_rule l _ _).mpr (Or.inl d)⟩
    rw [pair_total yz short,pair_total ab miss,s]

theorem long_count (l : Bool) :
    (∑ M : Finset I, ∑ N : Finset I, tag (M.card=5 ∧ N.card=2 ∧ LongArm l M N))=21 := by
  rw [Finset.sum_comm]
  have cell (M N : Finset I) := same_tag (long_index l M N)
  simp_rw [cell,tag_index]
  rw [size_sum]
  norm_num [Nat.choose]

private theorem recover_dyad {i : I} (n : N.card=2) (hi : i ∈ N) :
    N={i,total N-i} := by
  obtain ⟨y,z,yz,h⟩ := Finset.card_eq_two.mp n
  rw [pair_total yz h,h]
  rw [h,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with e|e
  · rw [e,show y+z-y=z by ring]
  · rw [e,show y+z-z=y by ring]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem matched_index (m : M.card=5) (N : Finset I) :
    N.card=2 ∧ Matched M N ↔ (N.card=2 ∧ total N=total Mᶜ) ∧ N≠Mᶜ := by
  have mm := (two_missing M).mp m
  constructor
  · rintro ⟨n,sub,tot⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<N.card)
    exact ⟨⟨n,tot⟩,fun e => (Finset.mem_compl.mp (show i ∈ Mᶜ from e ▸ hi)) (sub hi)⟩
  · rintro ⟨⟨n,tot⟩,ne⟩
    refine ⟨n,?_,tot⟩
    intro i hi
    by_contra out
    have g := recover_dyad n hi
    rw [tot] at g
    exact ne (g.trans (recover_dyad mm (Finset.mem_compl.mpr out)).symm)

theorem matched_per (M : Finset I) (m : M.card=5) :
    (∑ N : Finset I, tag (N.card=2 ∧ Matched M N))=2 := by
  have f (N : Finset I) :
      tag (N.card=2 ∧ Matched M N) =
      tag (N.card=2 ∧ total N=total Mᶜ) - tag (True ∧ N=Mᶜ) := by
    rw [same_tag (matched_index m N)]
    by_cases h : N=Mᶜ
    · subst N
      simp [tag,(two_missing M).mp m]
    · simp [tag,h]
  simp_rw [f]
  rw [Finset.sum_sub_distrib,dyad_count,tag_index]
  norm_num [tag]

theorem matched_count :
    (∑ M : Finset I, ∑ N : Finset I, tag (M.card=5 ∧ N.card=2 ∧ Matched M N))=42 := by
  have g (M : Finset I) :
      (∑ N : Finset I, tag (M.card=5 ∧ N.card=2 ∧ Matched M N))=tag (M.card=5)*2 := by
    simp_rw [tag_and (M.card=5),← Finset.mul_sum]
    by_cases h : M.card=5
    · rw [matched_per M h]
    · simp [tag,h]
  simp_rw [g]
  rw [← Finset.sum_mul,size_sum]
  norm_num [Nat.choose]

end RF.T41.Fourteen.Rows.Seven
