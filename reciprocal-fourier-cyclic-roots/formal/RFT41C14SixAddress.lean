module

public import RFT41C14SixReachIn

public section

/- Reindex a labelled layer predicate by any explicit injective encoding, without selecting
preferred row representatives or using a precounted catalogue. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

/-- Ordered pair of residue subsets for the width-six count. -/
abbrev Layers := @RF.T41.Fourteen.Rows.Five.KeyPair
/-- A permitted address maps to the two specified layers. -/
@[expose] def codeHit {α : Type} (P : α → Prop) (e : α → Layers) (X Y : Finset I) : Prop :=
  ∃ a, P a ∧ e a=(X,Y)

theorem code_mass {α : Type} [Fintype α] {i j : ℕ}
    (P : α → Prop) (e : α → Layers)
    (sizes : ∀ a, P a → (e a).1.card=i ∧ (e a).2.card=j)
    (inj : ∀ a b, P a → P b → e a=e b → a=b) :
    keyMass i j (accepts (codeHit P e))=∑ a,tag (P a) := by
  have column (X Y : Finset I) :
      tag (X.card=i ∧ Y.card=j)*accepts (codeHit P e) X Y =
        ∑ a, tag (P a ∧ (X,Y)=e a) := by
    by_cases h : codeHit P e X Y
    · obtain ⟨a,p,eq⟩ := h
      have dims := sizes a p
      rw [eq] at dims
      have good : codeHit P e X Y := ⟨a,p,eq⟩
      rw [Finset.sum_eq_single a]
      · change X.card=i ∧ Y.card=j at dims
        simp [tag,accepts,dims,good,p,eq]
      · intro b _ nb
        have no : ¬(P b ∧ (X,Y)=e b) := fun z =>
          nb (inj b a z.1 p (z.2.symm.trans eq.symm))
        rw [tag,ite_eq_right no]
      · simp
    · have no (a : α) : ¬(P a ∧ (X,Y)=e a) :=
        fun z => h ⟨a,z.1,z.2.symm⟩
      simp [tag,accepts,h,no]
  calc
    _ = ∑ t : Layers, ∑ a, tag (P a ∧ t=e a) := by
      rw [keyMass,Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => column X Y
    _ = _ := by rw [Finset.sum_comm]; simp_rw [tag_index]

/-- Centre, step and a choice of orientation. -/
abbrev SignedAddr := I × I × Bool
/-- The address has a nonzero step. -/
@[expose] def live (a : SignedAddr) := a.2.1≠0

theorem live_count : (∑ a : SignedAddr, tag (live a))=84 := by
  have nz : (∑ d : I, tag (d≠0))=6 := by
    have eq (d : I) : tag (d≠0)=tag (d ∈ (Finset.univ : Finset I).erase 0) := by
      apply same_tag
      simp
    simp_rw [eq]
    rw [tag_mem,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      show Fintype.card I=7 by decide]
    norm_num
  have inner (h : I) : (∑ y : I × Bool, tag (live (h,y)))=12 := by
    rw [Fintype.sum_prod_type]
    simp only [live,Finset.sum_const,Finset.card_univ,show Fintype.card Bool=2 by decide,
      nsmul_eq_mul,← Finset.mul_sum,nz]
    norm_num
  rw [Fintype.sum_prod_type]
  simp_rw [inner]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card I=7 by decide,nsmul_eq_mul]
  norm_num

/-- Affine position determined by the origin, step and multiplier. -/
@[expose] def place (h s a : I) := h+a*s
attribute [local instance] RF.T41.Fourteen.primeSeven

theorem place_ne (h : I) {s a b : I} (nz : s≠0) (ne : a≠b) :
    place h s a ≠ place h s b := by
  intro eq
  unfold place at eq
  exact ne (mul_right_cancel₀ nz (add_left_cancel eq))

theorem place_pair (h : I) {s a b : I} (nz : s≠0) (ne : a≠b) :
    ({place h s a,place h s b}:Finset I).card=2 :=
  Finset.card_eq_two.mpr ⟨_,_,place_ne h nz ne,rfl⟩

end RF.T41.Fourteen.Rows.SixTally
