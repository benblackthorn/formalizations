module

public import RFT41C14SafeTests

public section

/- A simultaneous pair in the linear graph yields the original
   time and frequency supports with no conjugation. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable {q : ℂ}

theorem no_pair (safe : NoSupport q) : Support.NoPair (V q) central := by
  rintro C hit proper zero ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have eq := balance C zero
  have non : (times C).Nonempty := by
    obtain ⟨s,hs⟩ := hit
    cases s with
    | inl i => exact ⟨i,(time_mem C i).mpr hs⟩
    | inr j =>
      have pos := Finset.card_pos.mpr
        (show (tones C).Nonempty from ⟨j,(tone_mem C j).mpr hs⟩)
      rw [← eq] at pos
      exact Finset.card_pos.mp pos
  obtain ⟨x,hx⟩ := u.property
  have miss : times C ≠ Finset.univ := by
    intro all
    have tx (i : Key) : x i = 0 := by
      have yes : Sum.inl i ∈ C := (time_mem C i).mp (all.symm ▸ Finset.mem_univ i)
      by_contra nz
      have nz' : u.val (.inl i) ≠ 0 := by rw [← hx,at_time]; exact nz
      exact Finset.mem_compl.mp ((hu _).mp nz') yes
    have z : x = 0 := funext tx
    apply proper
    ext s
    refine ⟨fun _ => Finset.mem_univ _,?_⟩
    intro _
    by_contra outside
    have bad := (hu s).mpr (Finset.mem_compl.mpr outside)
    rw [← hx,z,map_zero] at bad
    exact bad rfl
  apply safe _ _ eq non miss
  refine ⟨x,(fun j => v.val (.inr j)),?_,?_,?_,?_⟩
  · intro i
    have h := hu (.inl i)
    rwa [← hx,at_time,Finset.mem_compl,← time_mem] at h
  · intro j
    have h := hu (.inr j)
    rwa [← hx,at_frequency,Finset.mem_compl,← tone_mem] at h
  · intro j
    rw [tone_mem]
    exact hv (.inr j)
  · intro i
    have ann : differential q v.val i = 0 := by
      rw [← dual_read]
      exact Minor.pairs (⟨_,member q (Cap.pulse Key i)⟩ : V q) v
    change v.val (.inl i) + (∑ j : Key, q^(j.val*i.val) * v.val (.inr j)) = 0 at ann
    have e : (∑ j : Key, q^(j.val*i.val) * v.val (.inr j)) = -v.val (.inl i) := by
      rw [← zero_sub]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ann)
    rw [e,time_mem]
    simpa using hv (.inl i)

end RF.T41.Fourteen.PhysicalLength.Nonresonant
