module

public import Cyc22FixtureMomentLabels

public section

/- Choose any ordered pair of distinct holes and send +1,-1 to
those two original keys. One shared key gives a third hole. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Affine frequency with a prescribed step and intercept. -/
@[expose] def line (d c j : F) : F := d*j+c
/-- Preimage of the residue set along an affine line. -/
def pull (d c : F) (S : Finset F) : Finset F :=
  Finset.univ.filter fun j => line d c j ∈ S

theorem column_labels {d : F} (hd : d ≠ 0) (e : Bool) (c j : F) :
    place true d * place true (d⁻¹) = 1 ∧
    place true d * place false j + place e c = place e (line d c j) ∧
    place true d * place true j + place e c = place (!e) (line d c j) := by
  rw [stretch,stretch,stretch,mul_inv_cancel₀ hd,show place true 1=1 by decide]
  exact ⟨rfl,shift e c (d*j)⟩

theorem in_pull (d c : F) (S : Finset F) (j : F) :
    j ∈ pull d c S ↔ line d c j ∈ S := by simp [pull]

theorem line_inj {d : F} (hd : d ≠ 0) (c : F) : Function.Injective (line d c) := by
  intro i j h
  exact mul_left_cancel₀ hd (add_right_cancel h)

theorem line_onto {d : F} (hd : d ≠ 0) (c x : F) : ∃ j, line d c j = x := by
  refine ⟨d⁻¹*(x-c),?_⟩
  rw [line,← mul_assoc,mul_inv_cancel₀ hd,one_mul,sub_add_cancel]

theorem pull_size {d : F} (hd : d ≠ 0) (c : F) (S : Finset F) :
    (pull d c S).card = S.card := by
  have restore : (pull d c S).image (line d c) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact (in_pull d c S j).mp hj
    · intro hx
      obtain ⟨j,rfl⟩ := line_onto hd c x
      exact Finset.mem_image.mpr ⟨j,(in_pull d c S j).mpr hx,rfl⟩
  rw [← Finset.card_image_of_injective _ (line_inj hd c),restore]

private theorem anchor {p q : F} (pq : p ≠ q) :
    ∃ d c : F, d ≠ 0 ∧ line d c 1 = p ∧ line d c (-1) = q := by
  let d : F := 6*(p-q)
  let c : F := 6*(p+q)
  have one : 6+6=(1:F) := by decide
  refine ⟨d,c,mul_ne_zero (by decide : (6:F)≠0) (sub_ne_zero.mpr pq),?_,?_⟩
  · calc
      _ = (6+6)*p := by unfold line d c; ring
      _ = p := by rw [one,one_mul]
  · calc
      _ = (6+6)*q := by unfold line d c; ring
      _ = q := by rw [one,one_mul]

/-- Cover outside the unit pair, or a cover missing one further site with overlap. -/
@[expose]
def Window (M N : Finset F) : Prop :=
  (∀ j : F, j ∈ M ∨ j ∈ N ↔ Apart j) ∨
  ((∃ j, j ∈ M ∧ j ∈ N) ∧ ∃ n : F, Apart n ∧
    ∀ j, j ∈ M ∨ j ∈ N ↔ Apart j ∧ j ≠ n)

theorem choose_window (M N : Finset F) (size : M.card + N.card = 9)
    (cap : (M ∩ N).card ≤ 1) :
    ∃ d c : F, d ≠ 0 ∧ Window (pull d c M) (pull d c N) := by
  have mass := Finset.card_union_add_card_inter M N
  have holes : ((M ∪ N)ᶜ : Finset F).card = 2 ∨ ((M ∪ N)ᶜ : Finset F).card = 3 := by
    rw [Finset.card_compl,show Fintype.card F=11 by decide]
    omega
  have step (d c j : F) :
      j ∈ pull d c M ∨ j ∈ pull d c N ↔ line d c j ∉ (M ∪ N)ᶜ := by
    simp only [in_pull,Finset.mem_compl,not_not,Finset.mem_union]
  rcases holes with h|h
  · obtain ⟨p,q,pq,pair⟩ := Finset.card_eq_two.mp h
    obtain ⟨d,c,hd,hp,hq⟩ := anchor pq
    refine ⟨d,c,hd,Or.inl (fun j => ?_)⟩
    rw [step,pair,← hp,← hq]
    simp only [Finset.mem_insert,Finset.mem_singleton,(line_inj hd c).eq_iff,
      not_or,Apart]
  · have overlap : 0 < (M ∩ N).card := by
      rw [Finset.card_compl,show Fintype.card F=11 by decide] at h
      omega
    obtain ⟨p,q,r,pq,pr,qr,triple⟩ := Finset.card_eq_three.mp h
    obtain ⟨d,c,hd,hp,hq⟩ := anchor pq
    obtain ⟨n,hn⟩ := line_onto hd c r
    have away : Apart n := by
      constructor
      · intro en
        rw [en,hp] at hn
        exact pr hn
      · intro en
        rw [en,hq] at hn
        exact qr hn
    refine ⟨d,c,hd,Or.inr ⟨?_,n,away,fun j => ?_⟩⟩
    · obtain ⟨u,hu⟩ := Finset.card_pos.mp overlap
      obtain ⟨i,hi⟩ := line_onto hd c u
      refine ⟨i,?_⟩
      rw [in_pull,in_pull,hi]
      exact Finset.mem_inter.mp hu
    · rw [step,triple,← hp,← hq,← hn]
      simp only [Finset.mem_insert,Finset.mem_singleton,(line_inj hd c).eq_iff,
        not_or,Apart,and_assoc]

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
