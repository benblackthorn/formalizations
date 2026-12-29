module

public import RFT41C14SixDyadMatch

public section

/- One common line for every short marker. Exactly the two- and three-key cases of the disjoint
input. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {q : ℂ} {X Y M N : Finset I} {h i j c d : I}

/-- Centred minority layer and allowed frequencies for the two-hole configuration. -/
@[expose] def Reach5 (X Y M N : Finset I) : Prop :=
  ∃ h i j c d : I, (X ∪ Y)ᶜ={h} ∧ (∑ x ∈ Y,x)=(Y.card : I)*h ∧
    Mᶜ={i,j} ∧ i=c+d ∧ j=c-d ∧
    ((Y.card=2 ∧ N ⊆ {c}) ∨ (Y.card=3 ∧ N ⊆ {c+3*d,c-3*d}))

theorem matches_all (ya : 2≤Y.card) (yb : Y.card≤3) (anyN : N.Nonempty)
    (out : h ∉ Y) (ij : i≠j) (ci : i=c+d) (cj : j=c-d)
    (missing : ∀ t, t ∈ M ↔ t≠i ∧ t≠j) :
    (∀ n ∈ N, matched M Y h i j n) ↔
    (∑ x ∈ Y,x)=(Y.card : I)*h ∧
    ((Y.card=2 ∧ N ⊆ {c}) ∨ (Y.card=3 ∧ N ⊆ {c+3*d,c-3*d})) := by
  constructor
  · intro pass
    obtain ⟨p,hp⟩ := anyN
    have casesY : Y.card=2 ∨ Y.card=3 := by omega
    rcases casesY with y2|y3
    · have step (n : I) (hn : n ∈ N) : (∑ x ∈ Y,x)=2*h ∧ n=c :=
        (exact_image2 y2 out ij ci cj).mp (pass n hn).2
      refine ⟨by rw [y2,Nat.cast_ofNat]; exact (step p hp).1,.inl ⟨y2,?_⟩⟩
      exact fun n hn => Finset.mem_singleton.mpr (step n hn).2
    · have step (n : I) (hn : n ∈ N) :
          (∑ x ∈ Y,x)=3*h ∧ n ∈ ({c+3*d,c-3*d} : Finset I) := by
        obtain ⟨mn,img⟩ := pass n hn
        obtain ⟨ni,nj⟩ := (missing n).mp mn
        exact (exact_image3_shift y3 out ij ci cj ni nj).mp img
      exact ⟨by rw [y3,Nat.cast_ofNat]; exact (step p hp).1,
        .inr ⟨y3,fun n hn => (step n hn).2⟩⟩
  · rintro ⟨mid,e⟩ n hn
    rcases e with ⟨y2,sub⟩|⟨y3,sub⟩
    · have a := Finset.mem_singleton.mp (sub hn)
      rw [y2,Nat.cast_ofNat] at mid
      exact ⟨(missing n).mpr (off_center ij ci cj (.inl a)),
        (exact_image2 y2 out ij ci cj).mpr ⟨mid,a⟩⟩
    · have a := sub hn
      rw [Finset.mem_insert,Finset.mem_singleton] at a
      rw [y3,Nat.cast_ofNat] at mid
      have near := off_center ij ci cj (.inr a)
      exact ⟨(missing n).mpr near,
        (exact_image3_shift y3 out ij ci cj near.1 near.2).mpr ⟨mid,sub hn⟩⟩

theorem signed_reach5 (hq : IsPrimitiveRoot q 14)
    (six : X.card+Y.card=6) (sep : Disjoint X Y)
    (ya : 2≤Y.card) (yb : Y.card≤3) (m5 : M.card=5) (anyN : N.Nonempty) :
    Signed (-q) X Y M N ↔ Reach5 X Y M N := by
  have p6 : (X ∪ Y).card=6 := (Finset.card_union_of_disjoint sep).trans six
  have dim : (X ∪ Y).card=M.card+1 := by rw [p6,m5]
  have two : (Mᶜ).card=2 := by
    rw [Finset.card_compl,m5]
    change Fintype.card (ZMod 7)-5=2
    rw [ZMod.card]
  have gaps {i j : I} (pair : Mᶜ={i,j}) (t : I) :
      t ∈ M ↔ t≠i ∧ t≠j := by
    have e : t ∉ M ↔ t=i ∨ t=j := by
      rw [← Finset.mem_compl,pair,Finset.mem_insert,Finset.mem_singleton]
    simpa only [not_not,not_or] using not_congr e
  constructor
  · intro sol
    obtain ⟨h,one,hole⟩ := single_hole p6
    obtain ⟨i,j,ij,pair⟩ := Finset.card_eq_two.mp two
    obtain ⟨c,d,ci,cj⟩ := half_keys i j
    have pass := (same_packet hq sep dim ij hole (gaps pair)).mp sol
    obtain ⟨mid,shape⟩ := (matches_all ya yb anyN (hole_away one) ij ci cj
      (gaps pair)).mp pass
    exact ⟨h,i,j,c,d,one,mid,pair,ci,cj,shape⟩
  · rintro ⟨h,i,j,c,d,one,mid,pair,ci,cj,shape⟩
    have ij : i≠j := by
      intro eq
      rw [pair,eq] at two
      simp at two
    apply (same_packet hq sep dim ij (apart_from one) (gaps pair)).mpr
    exact (matches_all ya yb anyN (hole_away one) ij ci cj (gaps pair)).mpr ⟨mid,shape⟩

end RF.T41.Fourteen.Rows.Six
