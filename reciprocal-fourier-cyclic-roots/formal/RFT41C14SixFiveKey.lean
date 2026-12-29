module

public import RFT41C14SixGates

public section

/- On six disjoint input keys a five-key first frequency layer forces rank at least five
independently of the secondary equations. Only the signed zero test remains a caller. -/
open RF.T41.Fourteen.PhysicalLength renaming Key → G

noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

private theorem erase_sub (U : Side) (i : Label) (r : Bool) :
    keys (U.erase i) r ⊆ keys U r := by
  intro x hx
  rw [mem_keys] at hx ⊢
  exact (Finset.mem_erase.mp hx).2

theorem five_lower (hq : IsPrimitiveRoot q 14) (s : U.card=6)
    (m : (major V).card=5) (sep : Disjoint (major U) (minor U)) :
    5≤actual q (U,V) := by
  obtain ⟨i,mem⟩ := Finset.card_pos.mp (by omega : 0<U.card)
  have count : (U.erase i).card=5 := by rw [Finset.card_erase_of_mem mem,s]
  let X := keys (U.erase i) (mark U)
  let Y := keys (U.erase i) (!(mark U))
  have d : Disjoint X Y := Finset.disjoint_left.mpr (fun x hx hy =>
    Finset.disjoint_left.mp sep (erase_sub U i (mark U) hx) (erase_sub U i (!(mark U)) hy))
  have room : (X ∪ Y).card ≤ (major V).card := by
    rw [Finset.card_union_of_disjoint d]
    have f : X.card+Y.card=(U.erase i).card := key_sum _ _
    omega
  have lower : (U.erase i).card ≤ actual q (U.erase i,V) := by
    by_contra! bad
    have eq : Signed (-q) X Y (major V) (minor V) := (oriented hq (mark U) (mark V)).mp bad
    have h := (row_cut hq room).mp eq
    rw [(Seven.overlap_zero X Y).mpr d] at h
    omega
  rw [count] at lower
  exact le_trans lower (Seven.sub_rows q (show U.erase i ⊆ U from
    fun _ h => (Finset.mem_erase.mp h).2) V)

/-- Three disjoint input cases. This interface asks only the literal
signed relation predicate, not rank, counts, or sorted-mask data. -/
@[expose] def GateTest (q : ℂ) (i j b : ℕ) (f : Finset I → I) (G : Gate) : Prop :=
  ∀ X Y M N : Finset I, X.card=i → Y.card=j → Disjoint X Y →
    M.card=5 → N.card=b →
    (Signed (-q) X Y M N ↔ centred f X Y ∧ sent G M N)

/-- Three rank tests using the midpoint or the triple mean. -/
structure FiveKey (q : ℂ) : Prop where
  first : GateTest q 4 2 1 mid pivot
  second : GateTest q 3 3 1 Five.mean widePair
  third : GateTest q 3 3 2 Five.mean widePair

theorem gate_exact {i j b : ℕ} {f : Finset I → I} {G : Gate}
    (hq : IsPrimitiveRoot q 14) (test : GateTest q i j b f G)
    (s : i+j=6) (pos : 0<b) (u : shape i j U) (v : shape 5 b V)
    (sep : Disjoint (major U) (minor U)) :
    loss q U V = atKeys U (accepts (centred f))*atKeys V (accepts (sent G)) := by
  have su := u.size.trans s
  have sv := v.size
  unfold atKeys accepts
  rw [← tag_and]
  apply exact_one (q:=q) (V:=V) su (by omega) (five_lower hq su v.sizes.1 sep)
  rw [signed_at hq]
  exact test _ _ _ _ u.sizes.1 u.sizes.2 sep v.sizes.1 v.sizes.2

theorem gate_single {i j : ℕ} {f : Finset I → I} {G : Gate}
    (hq : IsPrimitiveRoot q 14) (test : GateTest q i j 1 f G)
    (s : i+j=6) :
    priced q i j 5 1 [(Seven.clipped,flat),(accepts (centred f),accepts (sent G))] := by
  intro U V u v
  simp only [value,add_zero,show atKeys V flat=1 by rfl,mul_one]
  by_cases d : Disjoint (major U) (minor U)
  · rw [gate_exact hq test s (by decide) u v d]
    have z : atKeys U Seven.clipped=0 := by
      rw [atKeys,Seven.clipped,(Seven.overlap_zero _ _).mpr d]
      rfl
    rw [z,zero_add]
  · have notrow : ¬centred f (major U) (minor U) := fun h => d (apart_of_centred h)
    have z : atKeys U (accepts (centred f))=0 := by
      simp only [atKeys,accepts,tag,ite_eq_right notrow]
    rw [z,zero_mul,add_zero]
    have b := overlap_balance U
    have p := u.size.trans s
    have nz : (major U ∩ minor U).card≠0 := fun h => d ((Seven.overlap_zero _ _).mp h)
    exact single_room hq p v (by decide) (by omega)

theorem gate_double (hq : IsPrimitiveRoot q 14) (test : GateTest q 3 3 2 Five.mean widePair) :
    priced q 3 3 5 2 [(inside,flat),(accepts (centred Five.mean),accepts (sent widePair))] := by
  intro U V u v
  simp only [value,add_zero,show atKeys V flat=1 by rfl,mul_one]
  by_cases d : Disjoint (major U) (minor U)
  · rw [gate_exact hq test (by decide) (by decide) u v d]
    have no : ¬(minor U ⊆ major U) := by
      have z := (Seven.overlap_zero _ _).mpr d
      have y := u.sizes.2
      rw [← Seven.common_full]
      omega
    have z : atKeys U inside=0 := by simp only [atKeys,inside,accepts,tag,ite_eq_right no]
    rw [z,zero_add]
  · have notrow : ¬centred Five.mean (major U) (minor U) := fun h => d (apart_of_centred h)
    have z : atKeys U (accepts (centred Five.mean))=0 := by
      simp only [atKeys,accepts,tag,ite_eq_right notrow]
    rw [z,zero_mul,add_zero]
    have b := overlap_balance U
    have p := u.size
    have nz : (major U ∩ minor U).card≠0 := fun h => d ((Seven.overlap_zero _ _).mp h)
    exact double_room hq u v (by decide) (by omega)

end RF.T41.Fourteen.Rows.SixTally
