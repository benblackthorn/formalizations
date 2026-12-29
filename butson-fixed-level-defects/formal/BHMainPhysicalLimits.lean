module

public import BHMainPhysicalDomains

public section

noncomputable section

namespace BHMain.Physical
open Filter
open scoped Topology

/-- Both rational shares tend to zero along one sequence at fixed exact level. -/
@[expose] def Common (k : ℕ) (F : ℕ → Frame) : Prop :=
  (∀ n, exactLevel k (F n).M ∧ 0 < E (F n).M ∧ 0 < E' (F n)) ∧
  Tendsto (fun n => Q (F n).M / E (F n).M) atTop (𝓝 0) ∧
  Tendsto (fun n => Q' (F n) / E' (F n)) atTop (𝓝 0)

/-- A common witness makes both rational shares and the straight-motion share arbitrarily small. -/
@[expose] def Simultaneous (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Frame,
    exactLevel k F.M ∧ 0 < E F.M ∧ 0 < E' F ∧
    Q F.M / E F.M < ε ∧ Q' F / E' F < ε ∧ V F.M / E F.M < ε

variable {k : ℕ} {F : ℕ → Frame}

theorem velocity_limit (h : Common k F) :
    Tendsto (fun n => V (F n).M / E (F n).M) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.1
    (fun n => (physical_velocity (h.1 n).1).1)
    (fun n => (physical_velocity (h.1 n).1).2)

theorem one_frame (h : Common k F) : Simultaneous k := by
  intro ε pos
  have e := (tendsto_order.mp h.2.1).2 ε pos
  have p := (tendsto_order.mp h.2.2).2 ε pos
  obtain ⟨n,left,right⟩ := (e.and p).exists
  obtain ⟨ok,den,mark⟩ := h.1 n
  exact ⟨F n, ok, den, mark, left, right, lt_of_le_of_lt (physical_velocity ok).2 left⟩

theorem all_zero (h : Simultaneous k) :
    sInf (ordinary k) = 0 ∧ sInf (marked k) = 0 ∧ sInf (straight k) = 0 := by
  refine ⟨Share.inf_zero (exactLevel k) Q E ?_ ?_,
    Share.inf_zero (fun F : Frame => exactLevel k F.M) Q' E' ?_ ?_,
    Share.inf_zero (exactLevel k) V E ?_ ?_⟩
  · intro M _ _
    let := M.finite
    exact Nat.cast_nonneg (BHT11Amplify.rational M.H)
  · intro ε pos
    obtain ⟨F,ok,den,_,bound,_,_⟩ := h ε pos
    exact ⟨F.M,ok,den,bound⟩
  · intro F _ _
    let := F.M.finite
    exact Nat.cast_nonneg (Exceptional.held (Rat.castHom ℂ) F.M.H F.a F.b)
  · intro ε pos
    obtain ⟨F,ok,_,den,_,bound,_⟩ := h ε pos
    exact ⟨F,ok,den,bound⟩
  · intro M _ _
    let := M.finite
    exact Nat.cast_nonneg (Pattern.velocities M.H)
  · intro ε pos
    obtain ⟨F,ok,den,_,_,_,bound⟩ := h ε pos
    exact ⟨F.M,ok,den,bound⟩

end BHMain.Physical
