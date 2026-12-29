module

public import Cyc22LiveFour

public section

/- Moving orientation, not the anti-linear opposite. In these labels
   B = −Vᶜ and the rank summand uses (B,Aᶜ), not (Vᶜ,Aᶜ). -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary
variable {q : ℂ} {A V : Finset G} {f h w : G → ℂ}

theorem freq_mem (V : Finset G) (j : G) : j ∈ freqZeros V ↔ -j ∉ V := by
  simp [freqZeros]

theorem freq_count (hv : V.card = 11) : (freqZeros V).card = 11 := by
  let e : ↥(freqZeros V) ≃ ↥(Vᶜ) :=
    ⟨fun i => ⟨-i.val, Finset.mem_compl.mpr ((freq_mem V i.val).mp i.property)⟩,
     fun i => ⟨-i.val, (freq_mem V _).mpr (by
       rw [neg_neg]
       exact Finset.mem_compl.mp i.property)⟩,
     fun i => Subtype.ext (neg_neg i.val), fun i => Subtype.ext (neg_neg i.val)⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_coe, half_compl hv] at hc
  exact hc

theorem frequency_reverse (V : Finset G) : freqZeros (freqZeros V) = V := by
  apply Finset.ext
  intro i
  simp only [freq_mem, neg_neg, not_not]

/-- Negated reflected Fourier signal divided by twenty-two. -/
@[expose] def weightLine (q : ℂ) (h : G → ℂ) (j : G) : ℂ := -(wave q h (-j)) / 22

theorem read_weight (hq : IsPrimitiveRoot q 22) (h : G → ℂ) (i : G) :
    wave q (weightLine q h) i = -h i := by
  have e : weightLine q h = fun j => (-1 : ℂ) * Cycle.backwards q h j := by
    funext j
    change -(wave q h (-j)) / 22 = -1 * ((22 : ℂ)⁻¹ * wave q h (-j))
    rw [div_eq_mul_inv]
    ring
  rw [e, wave_scale]
  change (-1 : ℂ) * Cycle.ft q (Cycle.backwards q h) i = _
  rw [Cycle.ft_backwards hq, neg_one_mul]

theorem moving_lines (hq : IsPrimitiveRoot q 22) (s : Lines q A V h w) :
    Lines q (freqZeros V) Aᶜ (weightLine q h) (wave q w) := by
  obtain ⟨eh,ew,fh,fw⟩ := s
  refine ⟨?_,fw,?_,?_⟩
  · intro j
    have h22 : (22 : ℂ) ≠ 0 := by norm_num
    have e : weightLine q h j ≠ 0 ↔ wave q h (-j) ≠ 0 := by
      constructor
      · intro n z
        exact n (by rw [weightLine, z, neg_zero, zero_div])
      · exact fun n => div_ne_zero (neg_ne_zero.mpr n) h22
    rw [e, fh (-j), Finset.mem_compl, freq_mem]
  · intro i
    rw [read_weight hq, compl_compl, neg_ne_zero]
    exact eh i
  · intro j
    have h22 : (22 : ℂ) ≠ 0 := by norm_num
    rw [wave_twice hq]
    rw [Finset.mem_compl, freq_mem, not_not, ← ew (-j)]
    exact ⟨fun n e => n (by rw [e, mul_zero]), fun n => mul_ne_zero h22 n⟩

theorem forward_fault (hq : IsPrimitiveRoot q 22) (s : Fault q A V f) :
    Fault q (freqZeros V) Aᶜ (wave q f) := by
  constructor
  · intro i hi
    exact s.2 i (by simpa using hi)
  · intro j hj
    rw [wave_twice hq, s.1 _ ((freq_mem V j).mp hj), mul_zero]

theorem backward_fault (hq : IsPrimitiveRoot q 22) (s : Fault q (freqZeros V) Aᶜ f) :
    Fault q A V (Cycle.backwards q f) := by
  constructor
  · intro i hi
    have he : -i ∈ freqZeros V := (freq_mem V _).mpr (by rw [neg_neg]; exact hi)
    change (22 : ℂ)⁻¹ * wave q f (-i) = 0
    rw [s.2 _ he, mul_zero]
  · intro i hi
    change Cycle.ft q (Cycle.backwards q f) i = 0
    rw [Cycle.ft_backwards hq]
    exact s.1 _ (fun h => Finset.mem_compl.mp h hi)

theorem clockwise (hq : IsPrimitiveRoot q 22) (s : Solid q A V) :
    Solid q (freqZeros V) Aᶜ := by
  constructor
  · obtain ⟨f,nf,hf⟩ := s.1
    refine ⟨wave q f, ?_, forward_fault hq hf⟩
    intro e
    apply nf
    apply Cycle.ft_injective hq
    change wave q f = wave q 0
    rw [e]
    funext i
    simp [wave]
  · intro g ng hg
    have he : wave q (Cycle.backwards q g) = g := Cycle.ft_backwards hq g
    have nf : Cycle.backwards q g ≠ 0 := by
      intro h
      apply ng
      rw [← he, h]
      funext i
      simp [wave]
    obtain ⟨ef,ew⟩ := s.2 _ nf (backward_fault hq hg)
    rw [he] at ew
    refine ⟨ew, ?_⟩
    intro j
    rw [← he, wave_twice hq]
    have h22 : (22 : ℂ) ≠ 0 := by norm_num
    rw [Finset.mem_compl, freq_mem, not_not, ← ef (-j)]
    exact ⟨fun n e => n (by rw [e, mul_zero]), fun n => mul_ne_zero h22 n⟩

theorem moving (hq : IsPrimitiveRoot q 22) (s : Live q A V) :
    Live q (freqZeros V) Aᶜ := by
  have r := ((live_solid q s.1 s.2.1).mp s).1
  have hr := solid_rank (half_compl s.1) (clockwise hq r)
  obtain ⟨h,w,hw⟩ := s.2.2.2
  exact ⟨freq_count s.2.1, half_compl s.1, hr, weightLine q h, wave q w, moving_lines hq hw⟩

end Cyc22.LengthInterface.Boundary
end
