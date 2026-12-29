module

public import RFT41C14SixSkewAddr

public section

/- For a fixed target dyad its centered omission and each of the two scaled omissions determine
a single quartet. No unordered dyad acquires a sign multiplicity. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- The first layer complements the dilated pair together with its midpoint. -/
@[expose] def band (l : Bool) (M N : Finset I) : Prop :=
  M=(insert (mid N) (Seven.spread l N))ᶜ

/-- Indicator of complementary layers after adjoining the midpoint. -/
@[expose] def baseFee := accepts (centred mid)
/-- Indicator of the midpoint and dilation condition. -/
@[expose] def bandFee (l : Bool) := accepts (band l)

theorem scaled_shape (l : Bool) {c d : I} (n : N.card=2) (e : N={c+d,c-d}) :
    band l M N ↔ Mᶜ={c,c+Seven.dial l*d,c-Seven.dial l*d} := by
  have order : insert (mid N) (Seven.spread l N)=
      ({c,c+Seven.dial l*d,c-Seven.dial l*d}:Finset I) := by
    rw [spread_shift l n e,mid_shift n e]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [band,order]
  constructor
  · intro eq
    rw [eq,compl_compl]
  · intro eq
    rw [← eq,compl_compl]

theorem band_scale (l : Bool) (n : N.card=2) :
    band l M N ↔ Six.Scale12 M N (Seven.dial l) := by
  constructor
  · intro p
    obtain ⟨c,d,nz,e⟩ := coordinates n
    exact ⟨c,d,nz,e,(scaled_shape l n e).mp p⟩
  · rintro ⟨c,d,_,e,s⟩
    exact (scaled_shape l n e).mpr s

theorem bands_separate (n : N.card=2) (s : band true M N) (w : band false M N) :
    False := by
  obtain ⟨c,d,nz,e⟩ := coordinates n
  have a := (scaled_shape true n e).mp s
  have b := (scaled_shape false n e).mp w
  rw [show Seven.dial true=2 by decide] at a
  rw [show Seven.dial false=4 by decide] at b
  have bad : place c d 2 ∈ Mᶜ := by rw [a]; simp [place]
  have view : Mᶜ={place c d 0,place c d 4,place c d (-4)} := by
    simp [b,place,sub_eq_add_neg]
  rw [view] at bad
  simp [place_ne c nz (by decide : (2:I)≠0),place_ne c nz (by decide : (2:I)≠4),
    place_ne c nz (by decide : (2:I)≠ -4)] at bad

theorem band_hits (l : Bool) (n : N.card=2) (b : band l M N) :
    (M ∩ N).card=2 := by
  have sub : N ⊆ M := by
    rw [show M=(insert (mid N) (Seven.spread l N))ᶜ from b]
    intro i h
    apply Finset.mem_compl.mpr
    intro bad
    rcases Finset.mem_insert.mp bad with e|e
    · rw [e] at h
      exact mid_absent n h
    · exact Finset.disjoint_left.mp (span_clear l n) e h
  have eq : M ∩ N=N := by
    ext i
    exact ⟨fun h => (Finset.mem_inter.mp h).2,fun h => Finset.mem_inter.mpr ⟨sub h,h⟩⟩
  rw [eq,n]

theorem band_size (l : Bool) (n : N.card=2) :
    ((insert (mid N) (Seven.spread l N))ᶜ : Finset I).card=4 := by
  obtain ⟨c,d,_,e⟩ := coordinates n
  have card := span_size l n
  have ne : c-Seven.dial l*d ≠ c+Seven.dial l*d := by
    intro eq
    rw [spread_shift l n e,eq] at card
    simp at card
  have sum : total (Seven.spread l N)=2*mid N := by
    rw [pair_total ne (spread_shift l n e),mid_shift n e]
    ring
  rw [Finset.card_compl,(add_center card sum).2.1,show Fintype.card I=7 by decide]

theorem countBand (l : Bool) : bill 4 2 (bandFee l)=42 := by
  have cell (M N : Finset I) :
      tag (M.card=4 ∧ N.card=2)*bandFee l M N =
      tag (N.card=2 ∧ M=(insert (mid N) (Seven.spread l N))ᶜ) := by
    rw [bandFee,accepts,band,← tag_and]
    apply same_tag
    constructor
    · exact fun p => ⟨p.1.2,p.2⟩
    · rintro ⟨n,e⟩
      exact ⟨⟨by rw [e,band_size l n],n⟩,e⟩
  rw [bill,keyMass,Finset.sum_comm]
  simp_rw [cell,tag_index]
  rw [size_sum]
  norm_num [Nat.choose]

end RF.T41.Fourteen.Rows.SixTally
