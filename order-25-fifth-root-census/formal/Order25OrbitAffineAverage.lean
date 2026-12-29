module

public import Order25OrbitAffineFrequencies

public section

/- Sum only over the four nonzero slopes and five literal offsets.
   The ordered double sum counts existence of the four strip labels,
   not the number of their choices. The orbit interpretation is separate. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

/-- The identity scale for translations and the identity substitution. -/
@[expose]
def u1 : Slope := ⟨1,by decide⟩
/-- The order-four scale given by multiplication by two. -/
@[expose]
def u2 : Slope := ⟨2,by decide⟩
/-- The order-four scale inverse to multiplication by two. -/
@[expose]
def u3 : Slope := ⟨3,by decide⟩
/-- The reflection scale −1 in the field of five elements. -/
@[expose]
def u4 : Slope := ⟨4,by decide⟩

theorem four (f : Slope → ℕ) :
    ∑ t : Slope, f t = f u1 + (f u2 + (f u3 + f u4)) := by
  have cover : (Finset.univ : Finset Slope) = {u1,u2,u3,u4} := by
    apply Finset.ext
    rintro ⟨t,ht⟩
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    rcases (show ∀ x : Five, x≠0 → x=1 ∨ x=2 ∨ x=3 ∨ x=4 by decide) t ht with
      e | e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext e)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext e)))
  rw [cover,Finset.sum_insert (show u1 ∉ ({u2,u3,u4} : Finset Slope) by decide),
      Finset.sum_insert (show u2 ∉ ({u3,u4} : Finset Slope) by decide),
      Finset.sum_insert (show u3 ∉ ({u4} : Finset Slope) by decide),Finset.sum_singleton]

theorem five (f : Five → ℕ) :
    ∑ x : Five, f x = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  have cover : (Finset.univ : Finset Five) = {0,1,2,3,4} := by
    apply Finset.ext
    intro t
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact (show ∀ x : Five, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 by decide) t
  rw [cover,Finset.sum_insert (show 0 ∉ ({1,2,3,4} : Finset Five) by decide),
      Finset.sum_insert (show 1 ∉ ({2,3,4} : Finset Five) by decide),
      Finset.sum_insert (show 2 ∉ ({3,4} : Finset Five) by decide),
      Finset.sum_insert (show 3 ∉ ({4} : Finset Five) by decide),Finset.sum_singleton]

theorem card_aff : Fintype.card Aff = 20 := by
  have h : Fintype.card Slope = 4 := by
    simp
  change Fintype.card (Slope × Five) = 20
  rw [Fintype.card_prod,h,ZMod.card]

theorem twenty_sum : ∑ c : Aff, weight c = 16400 := by
  rw [Fintype.sum_prod_type,four]
  simp only [five]
  decide

theorem each_row (a : Aff) :
    ∑ b : Aff, orderedCount a b = 16400 := by
  calc
    _ = ∑ b : Aff, weight (post a b) :=
      Finset.sum_congr rfl (fun b _ => ordered_count a b)
    _ = ∑ c : Aff, weight c := Equiv.sum_comp (post a) weight
    _ = _ := twenty_sum

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
