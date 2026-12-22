module

public import PEBookResults
import PECodecManyConverse

/-! # A communication bound from privacy of the list of reports -/

public section
noncomputable section

open Classical Finset

namespace PolylogExtractors.SplitState

section

variable {p : Params} {t : ℕ} {d : Bool}
    {μ : Word p.m → WordPair p.n → ℝ} {D : Decoder p.n p.m}

/-- Forget the reports and retain just the protocol transcript. -/
private theorem transcript_from_view (s : ∀ z, Source (μ z) 0) (w : PrivateList p d t μ D) :
    Private μ p.ℓ (1/(2:ℝ)^p.b) := by
  intro L h
  have q := Limit.independent_source p.n
  refine ⟨_,Mosaic.map_source q L,?_⟩
  intro z
  have v := w L h (fun _ _ _ => (id,id)) (.inr fun _ _ _ _ => rfl) z
  refine Code.tv_le (label_mass (s z) L) (label_mass q L) ?_
  intro U u
  rw [Mosaic.test_map,Mosaic.test_map,sub_le_iff_le_add']
  exact Copies.compare (s z) q v (fun r => U r.1) (fun r => u r.1)

/-- Each of the four possible transcripts is a rectangle. Its indicator
and its complement can both be read from the first marker. -/
private theorem one_bit_from_view (ht : 1 ≤ t) (hn : 0 < p.n) (hb : 2 ≤ p.b)
    (s : ∀ z, Source (μ z) 0) (w : PrivateList p d t μ D) :
    Private μ 1 (1/(2:ℝ)^(p.b-1)) := by
  intro L h
  have q := Limit.independent_source p.n
  refine ⟨_,Mosaic.map_source q L,?_⟩
  intro z
  have atom (i : WordPair 1) :
      |marginalLaw (μ z) L i - marginalLaw (independent p.n) L i| ≤ 1/(2:ℝ)^p.b := by
    let R := Budget.row (fun x y => L (x,y)) i
    have v : Limit.Visible p d t D (fun x => L x = i) := by
      have e : (fun x => L x = i) =
          (fun x : WordPair p.n => x.1 ∈ R.1 ∧ x.2 ∈ R.2) :=
        funext fun x => propext ((Budget.protocol h).mem x.1 x.2 i).symm
      rw [e]
      exact Limit.marker hn ht (fun x => x ∈ R.1) (fun y => y ∈ R.2)
    have vc : Limit.Visible p d t D (fun x => ¬ L x = i) := by
      obtain ⟨K,k,F,u,U,e⟩ := v
      exact ⟨K,k,F,u,fun a b => ¬ U a b,fun x => not_congr (e x)⟩
    have hi := Limit.visible_event s w v z
    have lo := Limit.visible_event s w vc z
    rw [Limit.complement (s z) (fun x => L x = i),
      Limit.complement q (fun x => L x = i)] at lo
    have law (r : WordPair p.n → ℝ) :
        marginalLaw r L i = Limit.chance r (fun x => L x = i) := by
      unfold marginalLaw Limit.chance Mosaic.Joint.prob
      refine sum_congr rfl fun x _ => ?_
      by_cases e : L x = i <;> simp [e]
    rw [law,law]
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  unfold tv
  calc
    _ ≤ (∑ _ : Ticket, 1/(2:ℝ)^p.b) / 2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun i _ => atom i) (by norm_num)
    _ = 1/(2:ℝ)^(p.b-1) := by
      have e : (2:ℝ)^p.b = 2^(p.b-1)*2 := by
        rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ p.b by omega)]
      rw [sum_const,card_univ,tickets,nsmul_eq_mul,e]
      norm_num
      field_simp
      ring

end

/-- The report comparison gives the communication bound even at zero budget. -/
theorem cost_from_view (p : Params) (t : ℕ) (d : Bool) (ht : 1 ≤ t) (hm : 1 ≤ p.m)
    (hb : 2 ≤ p.b) (hl : p.ℓ ≤ p.n) (μ : Word p.m → WordPair p.n → ℝ)
    (D : Decoder p.n p.m) (s : ∀ z, Source (μ z) 0)
    (ok : ∀ z x, 0 < μ z x → D x = some z) (w : PrivateList p d t μ D) :
    p.m + p.ℓ + 2*p.b ≤ p.n + 8 := by
  rcases Nat.eq_zero_or_pos p.ℓ with h|h
  · have hn := hm.trans (marker_bound p t d hb ht μ D s ok w)
    have c := converse p.n p.m 1 (p.b-1) hm (by omega) (le_refl 1) hn μ D s ok
      (one_bit_from_view ht hn hb s w)
    omega
  have c := converse p.n p.m p.ℓ p.b hm (by omega) h hl μ D s ok (transcript_from_view s w)
  omega

/-- Estimates uniform in all positive list lengths, including one request. -/
theorem report_cost : Paper.reportCost := by
  intro p t d ht hm hb hl μ D s ok w
  have h := cost_from_view p t d ht hm hb hl μ D s ok w
  refine ⟨h,?_,?_⟩
  · rintro rfl
    by_cases big : 2 ≤ t ∧ 2 ≤ p.m
    · have b := (manyConverse.2 p t big.2 hb big.1 μ D s ok).1 w
      rw [show (t+1)*(p.m-1) = (t+1)*p.m-(t+1) by rw [Nat.mul_sub,Nat.mul_one]] at b
      omega
    rcases not_and_or.mp big with small|one
    · rw [show t = 1 by omega,show (1+1)*p.m = p.m+p.m by omega]
      omega
    rw [show p.m = 1 by omega,mul_one]
    omega
  · rintro rfl
    by_cases big : 2 ≤ t ∧ 2 ≤ p.m
    · exact (manyConverse.2 p t big.2 hb big.1 μ D s ok).2 w
    rcases not_and_or.mp big with small|one
    · rw [show t = 1 by omega,one_mul]
      omega
    rw [show p.m = 1 by omega,mul_one]
    omega

end PolylogExtractors.SplitState
