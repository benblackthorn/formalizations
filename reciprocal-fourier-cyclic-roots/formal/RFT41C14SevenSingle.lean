module

public import RFT41C14SevenSeparate

public section

/- Raw labels at the single shared ROW key e and single omitted ROW key h. The two other short
keys are i,j. This does not impose any overlap assumption on the columns. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity

variable {ψ : ℂ} {X Y : Finset I} {h e i j a b : I}

/-- A single hole and a single overlap with two further positions in the smaller set. -/
structure Single (X Y : Finset I) (h e i j : I) : Prop where
  missing : (X ∪ Y)ᶜ={h}
  common : X ∩ Y={e}
  short : Y.erase e={i,j}
  ij : i≠j

theorem get_single (x4 : X.card=4) (y3 : Y.card=3) (u1 : (X ∩ Y).card=1) :
    ∃ h e i j : I, Single X Y h e i j := by
  have eq := Finset.card_union_add_card_inter X Y
  have size : ((X ∪ Y)ᶜ : Finset I).card=1 := by
    rw [Finset.card_compl,show Fintype.card I=7 by decide]
    omega
  obtain ⟨h,miss⟩ := singleton size
  obtain ⟨e,com⟩ := singleton u1
  have ye : e ∈ Y := (Finset.mem_inter.mp (show e ∈ X ∩ Y by rw [com]; simp)).2
  have y2 : (Y.erase e).card=2 := by rw [Finset.card_erase_of_mem ye,y3]
  obtain ⟨i,j,ij,p⟩ := Finset.card_eq_two.mp y2
  exact ⟨h,e,i,j,miss,com,p,ij⟩

theorem Single.raw (s : Single X Y h e i j) :
    h ∉ X ∧ h ∉ Y ∧ e ∈ X ∧ e ∈ Y ∧ i ∉ X ∧ i ∈ Y ∧ j ∉ X ∧ j ∈ Y := by
  have a : h ∉ X ∪ Y := Finset.mem_compl.mp (by rw [s.missing]; simp)
  have b := Finset.mem_inter.mp (show e ∈ X ∩ Y by rw [s.common]; simp)
  have short (x : I) (hx : x ∈ Y.erase e) : x ∉ X ∧ x ∈ Y := by
    obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hx
    refine ⟨fun hit => ne ?_,hy⟩
    have z := Finset.mem_inter.mpr ⟨hit,hy⟩
    rw [s.common] at z
    exact Finset.mem_singleton.mp z
  have u := short i (by rw [s.short]; simp)
  have v := short j (by rw [s.short]; simp)
  exact ⟨fun g => a (Finset.mem_union.mpr (.inl g)),fun g => a (Finset.mem_union.mpr (.inr g)),
    b.1,b.2,u.1,u.2,v⟩

theorem Single.distinct (s : Single X Y h e i j) :
    e≠h ∧ i≠h ∧ j≠h ∧ i≠e ∧ j≠e := by
  obtain ⟨a,b,c,_,d,f,g,k⟩ := s.raw
  exact ⟨fun l => a (l ▸ c),fun l => b (l ▸ f),fun l => b (l ▸ k),
    fun l => d (l.symm ▸ c),fun l => g (l.symm ▸ c)⟩

theorem Single.match_iff (s : Single X Y h e i j) (F g : I → ℂ) :
    matchOff X Y F g ↔ F h=0 ∧ g i=F i ∧ g j=F j := by
  obtain ⟨a,b,c,_,d,f,l,k⟩ := s.raw
  constructor
  · intro off
    exact ⟨by simpa [pad,RF.T41.Fourteen.Rows.Four.fill,b] using off h a,by simpa [pad,
        RF.T41.Fourteen.Rows.Four.fill,f] using (off i d).symm,
      by simpa [pad,RF.T41.Fourteen.Rows.Four.fill,k] using (off j l).symm⟩
  · rintro ⟨empty,si,sj⟩ x miss
    by_cases y : x ∈ Y
    · have ne : x≠e := fun z => miss (z.symm ▸ c)
      have hit := Finset.mem_erase.mpr ⟨ne,y⟩
      rw [s.short] at hit
      rw [pad,fill,ite_eq_left y]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hit
      rcases hit with rfl|rfl
      · exact si.symm
      · exact sj.symm
    · have hole : x ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr (by simp [miss,y])
      rw [s.missing] at hole
      rw [pad,fill,ite_eq_right y,Finset.mem_singleton.mp hole,empty]

/-- Explicit packet with its vanishing at h fixed. -/
@[expose] def basis (ψ : ℂ) (h a b : I) :=
  packet ψ a b (wave ψ (a*h)) (-wave ψ (b*h))

theorem basis_value (hp : IsPrimitiveRoot ψ 7) (h a b x : I) :
    basis ψ h a b x=wave ψ (a*(h-x))-wave ψ (b*(h-x)) := by
  rw [basis,packet,neg_mul,← join hp,← join hp,
    show a*h+a*(-x)=a*(h-x) by ring,show b*h+b*(-x)=b*(h-x) by ring]
  ring

theorem basis_zero (hp : IsPrimitiveRoot ψ 7) (h a b : I) : basis ψ h a b h=0 := by
  rw [basis_value hp,sub_self,mul_zero,mul_zero,sub_self]

theorem basis_unique (hp : IsPrimitiveRoot ψ 7) {A B : ℂ}
    (nz : A≠0 ∨ B≠0) (off : packet ψ a b A B h=0) :
    ∃ c : ℂ, c≠0 ∧ packet ψ a b A B=fun x => c*basis ψ h a b x := by
  rw [packet] at off
  let c := A * wave ψ (a*(-h))
  have cb : B*wave ψ (b*(-h))= -c := by unfold c; linear_combination off
  have live : c≠0 := by
    intro z
    have aa := (mul_eq_zero.mp z).resolve_right (wave_ne hp (a*(-h)))
    rw [z,neg_zero] at cb
    have bb := (mul_eq_zero.mp cb).resolve_right (wave_ne hp (b*(-h)))
    exact nz.elim (fun x => x aa) (fun y => y bb)
  refine ⟨c,live,?_⟩
  funext x
  have shifted (u : I) :
      wave ψ (u*(-x))=wave ψ (u*(-h))*wave ψ (u*(h-x)) := by
    rw [← join hp,show u*(-x)=u*(-h)+u*(h-x) by ring]
  rw [basis_value hp,packet,shifted a,shifted b,← mul_assoc,← mul_assoc B,cb]
  unfold c
  ring

end RF.T41.Fourteen.Rows.Seven
