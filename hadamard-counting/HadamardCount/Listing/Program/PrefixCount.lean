/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.RankCompression
public import HadamardCount.Listing.Program.ListingBasic

/-!
# Passing prefixes are realizations

`prefixes_length_le_boundedRealizations`: the number of passing prefixes of length `d` is at
most the number of realizations over the alphabet `D` of the leading `d × d` principal
submatrix of `G` at `n` columns. `prefixes_length_le_entryBoundedRealizations` also counts
only realizations with the given entry bound when it is at least `E`.
`prefixes_length_le_realizations` drops the alphabet.
-/

public section

namespace HadamardCount.Listing

/-- Distinct passing prefixes decode to distinct realizations of the leading principal
submatrix. Each entry is in `D` and within the entry bound when the bound is at least `E`. -/
theorem prefixes_length_le_entryBoundedRealizations {m d : ℕ} (E n : ℕ) (D : Alphabet)
    (G : ZMat m m) (B : Option ℕ) (hB : ∀ b, B = some b → E ≤ b)
    (hd : d≤m) : (prefixes E n D G d).length ≤
      (boundedRealizations D B (G.submatrix (Fin.castLE hd) (Fin.castLE hd)) :
        Set (ZMat d n)).ncard := by
  classical
  let ps := prefixes E n D G d
  let f (p : List ℕ) : ZMat d n := (decode E m n p).submatrix (Fin.castLE hd) id
  have hnd : ps.Nodup := prefixes_nodup E n D G d
  have hi : Set.InjOn f (ps.toFinset : Set (List ℕ)) := by
    intro p hp q hq he
    have hp' : p ∈ ps := List.mem_toFinset.mp hp
    have hq' : q ∈ ps := List.mem_toFinset.mp hq
    apply decode_prefix_inj hp' hq'
    intro i hid
    exact congrArg (fun M : ZMat d n => M ⟨i.val,hid⟩) he
  have hs : f '' (ps.toFinset : Set (List ℕ)) ⊆
      boundedRealizations D B (G.submatrix (Fin.castLE hd) (Fin.castLE hd)) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨hl,_,hv⟩ := mem_prefixes_iff.mp (show p ∈ ps from List.mem_toFinset.mp hp)
    refine ⟨?_, ?_⟩
    · change rowGram ((decode E m n p).submatrix (Fin.castLE hd) id) = _
      rw [rowGram_submatrix_rows]
      ext i j
      exact hv.2.2.2 (Fin.castLE hd i) (Fin.castLE hd j) (hl ▸ i.isLt) (hl ▸ j.isLt)
    · intro i j
      refine ⟨hv.2.2.1 (Fin.castLE hd i) (hl ▸ i.isLt) j, ?_⟩
      cases B with
      | none => trivial
      | some b =>
        have hb : E ≤ b := hB b rfl
        have hh := decodeRow_bounds E n ((p.reverse[(Fin.castLE hd i).val]?).getD 0) j
        change -(b : ℤ) ≤ decodeRow E n ((p.reverse[(Fin.castLE hd i).val]?).getD 0) j ∧
          decodeRow E n ((p.reverse[(Fin.castLE hd i).val]?).getD 0) j ≤ (b : ℤ)
        change -(E : ℤ) ≤ _ ∧ _ ≤ (E : ℤ) at hh
        exact ⟨by omega, by omega⟩
  calc
    ps.length = (ps.toFinset : Set (List ℕ)).ncard := by
      rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup hnd]
    _ = _ := hi.ncard_image.symm
    _ ≤ _ := Set.ncard_le_ncard hs ((Counting.realizations_finite ..).subset fun _ h => h.1)

/-- The number of passing prefixes is at most the number of realizations over `D` of the
leading principal submatrix. -/
theorem prefixes_length_le_boundedRealizations {m d : ℕ} (E n : ℕ) (D : Alphabet)
    (G : ZMat m m) (hd : d ≤ m) : (prefixes E n D G d).length ≤
      (boundedRealizations D none (G.submatrix (Fin.castLE hd) (Fin.castLE hd)) :
        Set (ZMat d n)).ncard :=
  prefixes_length_le_entryBoundedRealizations E n D G none (by simp) hd

/-- The number of passing prefixes of length `d` is at most the number of realizations of
the leading `d × d` principal submatrix of `G` at `n` columns. -/
theorem prefixes_length_le_realizations {m d : ℕ} (E n : ℕ) (D : Alphabet) (G : ZMat m m)
    (hd : d≤m) : (prefixes E n D G d).length ≤ realizationCount d n (G.submatrix (Fin.castLE hd)
      (Fin.castLE hd)) :=
  (prefixes_length_le_boundedRealizations E n D G hd).trans
    (Set.ncard_le_ncard (fun _ h => h.1) (Counting.realizations_finite ..))

end HadamardCount.Listing
