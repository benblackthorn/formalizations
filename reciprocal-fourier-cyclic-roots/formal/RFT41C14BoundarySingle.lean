module

public import RFT41C14BoundaryOne

public section

/- The 6+1 case is ruled out on the actual parity bits. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

variable {U V : Mask} {d x : Axis}

theorem Frame.single (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (one : few U = 1) (zero : (Both V).card = 0) : False := by
  let a := major U
  let y := part d a
  let z := part d (!a)
  let Z := layer V true
  have m := h.midpoint hq
  have non : 0 < Z.card := lt_of_le_of_lt (Nat.zero_le _) (h.flip.bound hq true)
  have top : Z.card < 7 := h.flip.no_full hq true
  obtain ⟨n,hn⟩ := singleton_key (layer U (!a)) one
  have nz : z n ≠ 0 := (h.toLive.part_at (!a) n).mpr ((hn n).mpr rfl)
  have hide : ∀ i, i ≠ n → z i = 0 :=
    fun i hi => h.toLive.hidden (!a) i (fun key => hi ((hn i).mp key))
  have hz (t : K) :
      image q y t + (stripe Z t:ℂ) * (ψ q (n*t) * z n) = 0 := by
    rw [← one_image hq z n hide]
    have e : (t ∈ layer V false → image q y t + image q z t = 0) ∧
        (t ∈ Z → image q y t - image q z t = 0) :=
      h.toLive.normal hq a false t
    by_cases k : t ∈ Z
    · simpa [stripe,k,sub_eq_add_neg] using e.2 k
    · simpa [stripe,k] using e.1 ((all_keys V m.2 zero t).resolve_right k)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < ((layer U a)ᶜ).card by
    rw [Finset.card_compl,ZMod.card]
    have r := h.no_full hq a
    omega)
  have yp : y p = 0 := h.toLive.hidden a p (Finset.mem_compl.mp hp)
  have kill : (∑ t : K, (stripe Z t:ℂ) * ψ q ((n-p)*t)) * z n = 0 := by
    calc
      _ = -(∑ t : K, ψ q ((-p)*t) * image q y t) := by
        rw [Finset.sum_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro t _
        have f : image q y t = -((stripe Z t:ℂ) * (ψ q (n*t) * z n)) := by
          rw [← zero_sub]
          exact eq_sub_iff_add_eq.mpr (hz t)
        rw [f,sub_eq_add_neg,add_mul,ψ_add hq]
        ring
      _ = 0 := by rw [inverse hq,yp,mul_zero,neg_zero]
  exact mul_ne_zero (stripe_nz hq Z non top (n-p)) nz kill

theorem Frame.two (h : Frame q U V d x) (hq : IsPrimitiveRoot q 14)
    (lt : few U < few V) :
    few U = 2 ∧ big U = 5 ∧ few V = 3 ∧ big V = 4 ∧ (Both V).card ≤ 1 := by
  rcases h.last hq lt with z|z
  · exact (h.single hq z.1 z.2.2.2).elim
  · have p := sum_sizes U
    have r := sum_sizes V
    have s := h.midpoint hq
    omega

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
