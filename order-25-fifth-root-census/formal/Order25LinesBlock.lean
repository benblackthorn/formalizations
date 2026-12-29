module

public import Order25LinesTone
public import Order25LinesFactor
import Order25LinesMoments

/-! Factor a five-row exponent block using its Gram identities. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The real sum of the two fifth roots with exponents ±1. -/
noncomputable def near : ℂ := tone 1 + tone 4
/-- The real sum of the two fifth roots with exponents ±2. -/
noncomputable def far : ℂ := tone 2 + tone 3

theorem trace_parts : near + far = -1 ∧ near * far = -1 := by
  have hs := orth 1 one_ne_zero
  rw [five_sum] at hs
  simp only [one_mul,tone_zero] at hs
  have h : near + far = -1 := by
    calc
      _ = (1 + (tone 1 + (tone 2 + (tone 3 + tone 4)))) - 1 := by
        unfold near far
        ring
      _ = -1 := by rw [hs]; ring
  refine ⟨h,?_⟩
  calc
    _ = near + far := by
      unfold near far
      rw [add_mul,mul_add,mul_add,← tone_add,← tone_add,← tone_add,← tone_add,
        show (1 : F)+2 = 3 by decide,show (1 : F)+3 = 4 by decide,
        show (4 : F)+2 = 1 by decide,show (4 : F)+3 = 2 by decide]
      ring
    _ = -1 := h

theorem six_cases (n : ℕ) (hn : n ≤ 5) :
    (n : ℂ)*near + (5-(n : ℂ))*far ≠ 0 := by
  intro hz
  obtain ⟨hs,hp⟩ := trace_parts
  have hh : -5*((n : ℂ)^2-5*n+5) = 0 := by
    calc
      _ = 25*(near*far) + (n : ℂ)*(5-n)*((near+far)^2-4*(near*far)) := by
        rw [hs,hp]
        ring
      _ = ((n : ℂ)*near + (5-n)*far) * ((n : ℂ)*far + (5-n)*near) := by ring
      _ = 0 := by rw [hz,zero_mul]
  have hx : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hh

theorem zero_present (f : F → F)
    (ha : (∑ i, tone (f i)) = 0)
    (hb : (∑ i, tone (-f i)) = 0) : ∃ i, f i = 0 := by
  by_contra hn
  let T := Finset.univ.filter (fun i : F => f i=1 ∨ f i=4)
  have ht : T.card ≤ 5 := by
    simpa [F,ZMod.card] using Finset.card_le_univ T
  have split (i : F) :
      (if f i=1 ∨ f i=4 then near-far else 0) + far = tone (f i) + tone (-f i) := by
    rcases residues (f i) with h|h|h|h|h
    · exact (hn ⟨i,h⟩).elim
    · rw [h,ite_eq_left (by decide : (1 : F)=1 ∨ (1 : F)=4),
        show -(1 : F)=4 by decide,sub_add_cancel]; rfl
    · rw [h,ite_eq_right (by decide : ¬ ((2 : F)=1 ∨ (2 : F)=4)),
        show -(2 : F)=3 by decide,zero_add]; rfl
    · rw [h,ite_eq_right (by decide : ¬ ((3 : F)=1 ∨ (3 : F)=4)),
        show -(3 : F)=2 by decide,zero_add]
      exact add_comm _ _
    · rw [h,ite_eq_left (by decide : (4 : F)=1 ∨ (4 : F)=4),
        show -(4 : F)=1 by decide,sub_add_cancel]
      exact add_comm _ _
  apply six_cases T.card ht
  calc
    _ = (T.card : ℂ)*(near-far) + 5*far := by ring
    _ = ∑ i : F, ((if f i=1 ∨ f i=4 then near-far else 0) + far) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp [T,F,ZMod.card,nsmul_eq_mul,mul_sub]
    _ = ∑ i, (tone (f i) + tone (-f i)) := Finset.sum_congr rfl fun i _ => split i
    _ = 0 := by rw [Finset.sum_add_distrib,ha,hb,add_zero]

/-- The five exponent rows evaluate to pairwise orthogonal complex rows. -/
@[expose]
def SmallGram (X : F → F → F) : Prop :=
  ∀ s t : F, s ≠ t → (∑ y, tone (X s y - X t y)) = 0

theorem complete_of_gram {X : F → F → F} (h : SmallGram X) : Complete X := by
  intro s t hst
  have hs : Function.Surjective (fun y => X s y-X t y) := by
    intro c
    let f := fun y => X s y-X t y-c
    have ha : (∑ y, tone (f y)) = 0 := by
      calc
        _ = (∑ y, tone (X s y-X t y))*tone (-c) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by
            change tone (X s y-X t y-c) = _
            rw [sub_eq_add_neg (X s y-X t y) c,tone_add]
        _ = 0 := by rw [h s t hst,zero_mul]
    have hb : (∑ y, tone (-f y)) = 0 := by
      calc
        _ = (∑ y, tone (X t y-X s y))*tone c := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← tone_add]
          exact congrArg tone (by unfold f; ring)
        _ = 0 := by rw [h t s (Ne.symm hst),zero_mul]
    obtain ⟨y,hy⟩ := zero_present f ha hb
    exact ⟨y,sub_eq_zero.mp hy⟩
  exact ⟨(self_iff _).mpr hs,hs⟩

theorem block_factor {X : F → F → F} (h : SmallGram X) :
    ∃ (π ρ : Equiv.Perm F) (b : F → F),
      ∀ s y, X s (ρ y) = X s 0 + y * π s + b y :=
  factor (complete_of_gram h)

end LegendrePairs.Order25.Lines
