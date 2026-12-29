module

public import Cyc22RadialStep

public section

open scoped BigOperators

/- The same column gauge carries w and d. The left line h is carried
   with the row gauge. This is ordinary transpose, not conjugation. -/
namespace Cyc22.LengthInterface.Boundary.Flux.Shore
open Gate

variable {q z : ℂ} {A V : Finset G} {h w d r c : Vec} {a b : Step}

theorem moved_off (a : Step) (S : Finset G) (i : G) :
    act a i ∈ (move a S)ᶜ ↔ i ∈ Sᶜ := by
  rw [Finset.mem_compl,Finset.mem_compl,Gate.moved]

private theorem keep {g : Vec} {T : Finset G} (a : Step) (nr : ∀ i, r i ≠ 0)
    (p : ExactSupport g T) : ExactSupport (slideVec a r g) (move a T) := by
  intro j
  obtain ⟨i,rfl⟩ := (act a).surjective j
  rw [carry_apply,Gate.moved,← p i]
  exact ⟨fun n e => n (by rw [e,zero_div]),fun n => div_ne_zero n (nr i)⟩

private theorem keep_off (f : Law q z a b r c) {g : Vec} {T : Finset G}
    (p : ExactSupport (wave q g) Tᶜ) :
    ExactSupport (wave z (slideVec b c g)) (move a T)ᶜ := by
  intro j
  obtain ⟨i,rfl⟩ := (act a).surjective j
  rw [carry_wave f,moved_off,← p i]
  exact ⟨fun n e => n (by rw [e,mul_zero]),fun n => mul_ne_zero (f.row_ne i) n⟩

theorem lines (f : Law q z a b r c) (s : Lines q A V h w) :
    Lines z (move a A) (move b V) (slideVec a r h) (slideVec b c w) :=
  ⟨keep a f.row_ne s.1,keep b f.col_ne s.2.1,
    keep_off (exchange f) s.2.2.1,keep_off f s.2.2.2⟩

theorem directions (f : Law q z a b r c) (p : Path q A V h d) :
    Path z (move a A) (move b V) (slideVec a r h) (slideVec b c d) := by
  constructor
  · intro k hk
    obtain ⟨i,rfl⟩ := (act a).surjective k
    rw [carry_apply,carry_wave f,← mul_assoc,div_mul_cancel₀ _ (f.row_ne i)]
    exact p.1 i ((Gate.moved _ _ _).mp hk)
  intro k hk
  obtain ⟨j,rfl⟩ := (act b).surjective k
  rw [carry_wave (exchange f),carry_apply,mul_comm (c j),mul_assoc,
    mul_comm (c j),div_mul_cancel₀ _ (f.col_ne j)]
  exact p.2 j ((moved_off _ _ _).mp hk)

private theorem sum_labels (a : Step) (S T : Finset G) (x y : Vec)
    (labels : ∀ i, act a i ∈ T ↔ i ∈ S) (law : ∀ i ∈ S, x i = y (act a i)) :
    (∑ i ∈ S, x i) = ∑ j ∈ T, y j := by
  refine Finset.sum_bij (fun i _ => act a i) (fun i hi => (labels i).mpr hi) ?_ ?_ law
  · exact fun _ _ _ _ e => (act a).injective e
  intro j hj
  obtain ⟨i,rfl⟩ := (act a).surjective j
  exact ⟨i,(labels i).mp hj,rfl⟩

theorem counts (f : Law q z a b r c) (s : Lines q A V h w) (d : Vec) :
    count q A V w d = count z (move a A) (move b V) (slideVec b c w) (slideVec b c d) := by
  unfold count
  apply congrArg₂ (fun x y : ℂ => x-y)
  · refine sum_labels a _ _ _ _ (moved_off a A) ?_
    intro i hi
    have nz := (s.2.2.2 i).mpr hi
    have e : wave q d i = wave q d i / wave q w i * wave q w i := (div_eq_iff nz).mp rfl
    rw [carry_wave f,carry_wave f]
    symm
    rw [div_eq_iff (mul_ne_zero (f.row_ne i) nz),mul_left_comm,← e]
  refine sum_labels b _ _ _ _ (Gate.moved b V) ?_
  intro j hj
  have nz := (s.2.1 j).mpr hj
  have e : d j = d j / w j * w j := (div_eq_iff nz).mp rfl
  rw [carry_apply,carry_apply]
  symm
  rw [div_eq_iff (div_ne_zero nz (f.col_ne j)),← mul_div_assoc,← e]

end Cyc22.LengthInterface.Boundary.Flux.Shore
