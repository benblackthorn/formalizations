module

public import RFT41C14SixOffsets

public section

/- The original labelled (3,3) by (4,2) square with no repeated input and exactly one repeated
target. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {X Y M N : Finset I} {h i j k n : I}

/-- One missing residue and a second-layer sum equal to three times that residue. -/
@[expose] def CosetRows (X Y : Finset I) : Prop :=
  ∃ h : I, (X ∪ Y)ᶜ={h} ∧ (∑ x ∈ Y,x)=3*h

/-- Three omitted frequencies and a pair with one shared omission and prescribed spacing. -/
@[expose] def Target01 (M N : Finset I) : Prop :=
  ∃ i j k n c d s : I, Mᶜ={i,j,k} ∧ N={i,n} ∧ j=c+d ∧ k=c-d ∧
    n=c+s ∧ (s=3*d ∨ s= -(3*d)) ∧ (i=c-s ∨ i=c+3*s)

/-- Single-hole row condition and the shared-omission frequency condition. -/
@[expose] def Shape01 (X Y M N : Finset I) : Prop := CosetRows X Y ∧ Target01 M N

theorem target_distinct (m4 : M.card=4) (head : Mᶜ={i,j,k}) : Gaps M i j k := by
  have mc : (Mᶜ).card=3 := by
    rw [Finset.card_compl,m4]
    change Fintype.card (ZMod 7)-4=3
    rw [ZMod.card]
  have bad (u v : I) (sub : Mᶜ ⊆ ({u,v} : Finset I)) : False := by
    have a := Finset.card_le_card sub
    have b := Finset.card_insert_le u ({v} : Finset I)
    rw [Finset.card_singleton] at b
    omega
  refine ⟨?_,?_,?_,head⟩
  · intro e
    apply bad j k
    rw [head,e]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    exact hx.elim Or.inl id
  · intro e
    apply bad j k
    rw [head,e]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    exact hx.elim Or.inr id
  · intro e
    apply bad i k
    rw [head,e]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    exact hx.imp id (fun t => t.elim id id)

theorem signed01_at (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y3 : Y.card=3) (sep : Disjoint X Y)
    (m4 : M.card=4) (one : (X ∪ Y)ᶜ={h}) (g : Gaps M i j k) (mn : n ∈ M) :
    Signed (-q) X Y M {i,n} ↔ (∑ x ∈ Y,x)=3*h ∧
      ∃ c d s : I, j=c+d ∧ k=c-d ∧ n=c+s ∧
        (s=3*d ∨ s= -(3*d)) ∧ (i=c-s ∨ i=c+3*s) := by
  have p6 : (X ∪ Y).card=6 := by rw [Finset.card_union_of_disjoint sep,x3,y3]
  have ni : n≠i := fun e => g.out.1 (e ▸ mn)
  have nj : n≠j := fun e => g.out.2.1 (e ▸ mn)
  have nk : n≠k := fun e => g.out.2.2 (e ▸ mn)
  have out := hole_away one
  rw [border_iff hq sep p6 m4 one g,det01 (seven_root hq) one g mn,
    exact_image3 y3 out g.jk nj nk,exact_image3 y3 out g.jk g.ij g.ik,
    exact_image3 y3 out g.ik ni nk,← offset01 g.ij g.ik g.jk ni]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨a,b,e.imp And.right And.right⟩
  · rintro ⟨a,b,e⟩
    exact ⟨⟨a,b⟩,e.imp (fun t => ⟨a,t⟩) (fun t => ⟨a,t⟩)⟩

theorem shape01_iff (hq : IsPrimitiveRoot q 14)
    (x3 : X.card=3) (y3 : Y.card=3) (sep : Disjoint X Y)
    (m4 : M.card=4) (n2 : N.card=2) (v1 : (M ∩ N).card=1) :
    Signed (-q) X Y M N ↔ Shape01 X Y M N := by
  constructor
  · intro sol
    obtain ⟨h,one⟩ := separated_hole x3 y3 sep
    obtain ⟨i,j,k,n,g,mn,pair⟩ := single_target m4 n2 v1
    rw [pair] at sol
    obtain ⟨mid,c,d,s,e⟩ := (signed01_at hq x3 y3 sep m4 one g mn).mp sol
    exact ⟨⟨h,one,mid⟩,i,j,k,n,c,d,s,g.gone,pair,e⟩
  · rintro ⟨⟨h,one,mid⟩,i,j,k,n,c,d,s,head,pair,e⟩
    have g := target_distinct m4 head
    obtain ⟨a,joint⟩ := Finset.card_eq_one.mp v1
    obtain ⟨ma,na⟩ := at_joint joint
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at na
    have an := na.resolve_left (fun eq => g.out.1 (eq ▸ ma))
    have mn : n ∈ M := an ▸ ma
    rw [pair]
    exact (signed01_at hq x3 y3 sep m4 one g mn).mpr ⟨mid,c,d,s,e⟩

theorem literal_rank01 (hq : IsPrimitiveRoot q 14) (r e : Bool)
    (x3 : (keys U r).card=3) (y3 : (keys U (!r)).card=3)
    (u0 : Disjoint (keys U r) (keys U (!r)))
    (m4 : (keys V e).card=4) (n2 : (keys V (!e)).card=2)
    (v1 : (keys V e ∩ keys V (!e)).card=1) :
    actual q (U,V) =
      if Shape01 (keys U r) (keys U (!r)) (keys V e) (keys V (!e)) then 5 else 6 :=
  exact33 hq r e x3 y3 m4 n2
    ((oriented hq r e).trans (shape01_iff hq x3 y3 u0 m4 n2 v1))

end RF.T41.Fourteen.Rows.Six
