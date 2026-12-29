module

public import RFT41C14SixAtlas

public section

/- The two atoms span the long kernel for all three incidences when X and Y are disjoint. Both
markers use one vector. -/
open RF.T41.Fourteen.Rows.Four renaming wave_ne → wave_live

noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four
open RF.T41.Fourteen.Rows.Capacity

variable {q ψ : ℂ} {X Y M N P : Finset I} {h i j k s t : I}

/-- Corrected Fourier sum of the wave difference in the border calculation. -/
@[expose] def borderEntry (ψ : ℂ) (P Y : Finset I) (h i k n : I) :=
  shot ψ P Y (atom ψ h i k) n

/-- Two-by-two determinant of the corrected border entries. -/
@[expose] def borderDet (ψ : ℂ) (P Y : Finset I) (h i j k s t : I) :=
  borderEntry ψ P Y h i k s * borderEntry ψ P Y h j k t -
  borderEntry ψ P Y h j k s * borderEntry ψ P Y h i k t

theorem two_solution {a b c d : ℂ} (det : a*d-b*c=0) :
    ∃ α β : ℂ, (α≠0 ∨ β≠0) ∧ α*a+β*b=0 ∧ α*c+β*d=0 := by
  by_cases hb : b=0
  · by_cases hd : d=0
    · exact ⟨0,1,.inr one_ne_zero,by rw [hb]; ring,by rw [hd]; ring⟩
    · exact ⟨d,-c,.inl hd,by linear_combination det,by ring⟩
  · exact ⟨b,-a,.inl hb,by ring,by linear_combination -det⟩

theorem plane_live (hp : IsPrimitiveRoot ψ 7) (one : Pᶜ={h})
    (g : Gaps M i j k) {α β : ℂ} (nz : α≠0 ∨ β≠0) :
    ∃ x ∈ P, α*atom ψ h i k x + β*atom ψ h j k x ≠ 0 := by
  by_contra! van
  let F := fun x => α*atom ψ h i k x + β*atom ψ h j k x
  have same : ∀ x ∈ P, F x = α*atom ψ h i k x + β*atom ψ h j k x :=
    fun _ _ => rfl
  have zero (n : I) : rowSum ψ P F n=0 := zero_sum ψ van n
  rcases nz with na | nb
  · have bad := zero i
    rw [sum_combination same,spike hp (apart_from one),spike hp (apart_from one)] at bad
    simp only [ite_true,ite_eq_right g.ij,ite_eq_right g.ik,
      sub_zero,mul_zero,add_zero] at bad
    exact mul_ne_zero na (mul_ne_zero (by norm_num) (wave_live hp _)) bad
  · have bad := zero j
    rw [sum_combination same,spike hp (apart_from one),spike hp (apart_from one)] at bad
    simp only [ite_true,ite_eq_right g.ij.symm,ite_eq_right g.jk,
      sub_zero,mul_zero,zero_add] at bad
    exact mul_ne_zero nb (mul_ne_zero (by norm_num) (wave_live hp _)) bad

theorem rebuild_disjoint (sep : Disjoint X Y) {F : I → ℂ}
    (live : ∃ x ∈ X ∪ Y, F x ≠ 0)
    (long : ∀ n ∈ M, rowSum ψ (X ∪ Y) F n = 0)
    (short : ∀ n ∈ N, shot ψ (X ∪ Y) Y F n = 0) : Signed ψ X Y M N := by
  refine ⟨F,F,?_,?_,?_⟩
  · obtain ⟨x,hx,ne⟩ := live
    rcases Finset.mem_union.mp hx with a|b
    · exact .inl ⟨x,a,ne⟩
    · exact .inr ⟨x,b,ne⟩
  · intro n hn
    exact (Five.split_sum ψ sep F n).symm.trans (long n hn)
  · intro n hn
    have e := short n hn
    rw [shot,Five.split_sum ψ sep F n] at e
    linear_combination e

theorem border_iff (hq : IsPrimitiveRoot q 14) (sep : Disjoint X Y)
    (p6 : (X ∪ Y).card=6) (m4 : M.card=4) (one : (X ∪ Y)ᶜ={h})
    (g : Gaps M i j k) (s t : I) :
    Signed (-q) X Y M {s,t} ↔ borderDet (-q) (X ∪ Y) Y h i j k s t=0 := by
  have hp := seven_root hq
  have inc : Y ⊆ X ∪ Y := fun _ hy => Finset.mem_union.mpr (.inr hy)
  constructor
  · intro sol
    obtain ⟨F,live,long,short⟩ := no_overlap sep sol
    have room : (X ∪ Y).card ≤ (M ∪ ({i,j} : Finset I)).card := by rw [p6,g.under m4]
    obtain ⟨α,β,eq⟩ := plane hq (apart_from one) room rfl g.ij g.ik g.jk
      g.out.1 g.out.2.1 g.out.2.2 long
    by_contra ne
    exact plane_killed eq inc live (short s (by simp)) (short t (by simp)) ne
  · intro det
    unfold borderDet borderEntry at det
    obtain ⟨α,β,nz,es,et⟩ := two_solution det
    let F := fun x => α*atom (-q) h i k x + β*atom (-q) h j k x
    have same : ∀ x ∈ X ∪ Y, F x = α*atom (-q) h i k x + β*atom (-q) h j k x :=
      fun _ _ => rfl
    refine rebuild_disjoint (F := F) sep (plane_live hp one g nz) ?_ ?_
    · intro n hn
      have ni : n≠i := fun e => g.out.1 (e ▸ hn)
      have nj : n≠j := fun e => g.out.2.1 (e ▸ hn)
      have nk : n≠k := fun e => g.out.2.2 (e ▸ hn)
      rw [sum_combination same,spike hp (apart_from one),spike hp (apart_from one)]
      simp only [ite_eq_right ni,ite_eq_right nj,ite_eq_right nk,sub_self,mul_zero,add_zero]
    · intro n hn
      rw [shot_combination same inc]
      rcases Finset.mem_insert.mp hn with e|e
      · rw [e]
        exact es
      · rw [Finset.mem_singleton.mp e]
        exact et

end RF.T41.Fourteen.Rows.Six
