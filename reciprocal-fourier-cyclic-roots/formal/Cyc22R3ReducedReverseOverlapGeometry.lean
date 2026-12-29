module

public import Cyc22ReducedChannelSupportDichotomy

public section

/-! The cap-ten r=3 overlap prerequisite, not the w=0 or w=1 endgame. C and D are the two
five-site original output masks on identical ZMod 11 key labels. Reverse reduced rows have
budgets 6 and 2, corresponding to original time parity sizes 7 and 3. The reduced geometry alone
also allows the equal-mask branch, with the small row dead; it must not be mistaken for a proof
that w≤1. The extra actual input is the positive prime support bound on the original nonzero
three-site time slice b. With the same ξ mapping to q^12 and H=support of Fourier_ξ(b), one
needs 12≤3+|H|. Here H⊆C∪D comes from 2·Fourier_ξ(b)=Fourier_ξ(a+b)−Fourier_ξ(a−b). C and D are
read at original `c22ActualSiteAtCRT 0/1 r`, not translated or reflected supports. Only the
resulting support-set implication is proved below. No unsettled moment, support scan, or runtime
claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22_r3_card_compl_le_degree (S : Finset (ZMod 11)) (d : ℕ)
    (w : ZMod 11 → ZMod 11) (hPoly : C22InReducedPolynomialSpace d w) (hLive : w ≠ 0)
    (hOff : ∀ x ∉ S, w x = 0) : 11 - S.card ≤ d := by
  have hSub : Sᶜ ⊆ c22ReducedZeroSites w := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,hOff x (Finset.mem_compl.mp hx)⟩
  have hBound := (Finset.card_le_card hSub).trans
    (c22_reduced_nonzero_zeroSites_card_le d w hPoly hLive)
  simpa only [Finset.card_compl,ZMod.card] using hBound

/-- The small reverse row, if live, gives at most one shared key.
If it reduces to zero, the large live row is supported on the
intersection and forces both literal five-site masks to coincide. -/
theorem c22_r3_reduced_reverse_overlap_dichotomy (C D : Finset (ZMod 11))
    (hC : C.card = 5) (hD : D.card = 5) (u v : ZMod 11 → ZMod 11)
    (hU : C22InReducedPolynomialSpace 6 u) (hV : C22InReducedPolynomialSpace 2 v)
    (hSigns : C22ReducedChannelSigns C D u v) (hLive : u ≠ 0 ∨ v ≠ 0) :
    (u ≠ 0 ∧ v ≠ 0 ∧ (C ∩ D).card ≤ 1) ∨
    (u ≠ 0 ∧ v = 0 ∧ C = D) := by
  classical
  have hSizes := Finset.card_union_add_card_inter C D
  by_cases hv : v = 0
  · have hu : u ≠ 0 := hLive.resolve_right (fun h => h hv)
    have hOff (x : ZMod 11) (hx : x ∉ C ∩ D) : u x = 0 := by
      have h0 : v x = 0 := congrFun hv x
      by_cases hxC : x ∈ C
      · have hxD : x ∉ D := fun h => hx (Finset.mem_inter.mpr ⟨hxC,h⟩)
        exact (hSigns.1 x hxD).trans h0
      · rw [hSigns.2 x hxC,h0,neg_zero]
    have hEnough := c22_r3_card_compl_le_degree (C ∩ D) 6 u hU hu hOff
    have hEqC : C ∩ D = C :=
      Finset.eq_of_subset_of_card_le (fun _ hx => (Finset.mem_inter.mp hx).1) (by omega)
    have hEqD : C ∩ D = D :=
      Finset.eq_of_subset_of_card_le (fun _ hx => (Finset.mem_inter.mp hx).2) (by omega)
    exact Or.inr ⟨hu,hv,hEqC.symm.trans hEqD⟩
  · have hOffUnion (x : ZMod 11) (hx : x ∉ C ∪ D) : v x = 0 := by
      have hxC : x ∉ C := fun h => hx (Finset.mem_union.mpr (Or.inl h))
      have hxD : x ∉ D := fun h => hx (Finset.mem_union.mpr (Or.inr h))
      exact c22_eq_neg_self_zero (v x) ((hSigns.1 x hxD).symm.trans (hSigns.2 x hxC))
    have hEnough := c22_r3_card_compl_le_degree (C ∪ D) 2 v hV hv hOffUnion
    have hSmall : (C ∩ D).card ≤ 1 := by omega
    have hu : u ≠ 0 := by
      intro hu0
      have hOffInter (x : ZMod 11) (hx : x ∉ C ∩ D) : v x = 0 := by
        have h0 : u x = 0 := congrFun hu0 x
        by_cases hxC : x ∈ C
        · have hxD : x ∉ D := fun h => hx (Finset.mem_inter.mpr ⟨hxC,h⟩)
          exact (hSigns.1 x hxD).symm.trans h0
        · exact neg_eq_zero.mp ((hSigns.2 x hxC).symm.trans h0)
      have hImpossible := c22_r3_card_compl_le_degree (C ∩ D) 2 v hV hv hOffInter
      omega
    exact Or.inl ⟨hu,hv,hSmall⟩

/-- The exact additional three-site uncertainty input, expressed on the
common literal key space. H is the actual transform support of the
smaller time slice, not the support of its reduction. -/
theorem c22_r3_overlap_le_one_of_three_site_prime_support_floor
    (C D H : Finset (ZMod 11)) (hC : C.card = 5) (hD : D.card = 5)
    (hContained : H ⊆ C ∪ D) (hUncertainty : 12 ≤ 3 + H.card) :
    (C ∩ D).card ≤ 1 := by
  have hSizes := Finset.card_union_add_card_inter C D
  have hBound := Finset.card_le_card hContained
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
