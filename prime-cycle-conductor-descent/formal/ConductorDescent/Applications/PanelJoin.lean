module

public import ConductorDescent.Applications.PanelPairs

/-!
# Combining the comparisons

Eligible partners have the same lower key, so they cannot
belong to distinct windows. The two sides of a panel can
also be exchanged before proceeding to finer columns.
-/

public section

namespace ConductorDescent.Pentagon.Panels

variable {lo mid hi : ℕ} {xs ys : List ℕ} {gs hs : List Group}

theorem Covers.join (h : Covers lo mid xs gs) (g : Covers mid hi ys hs)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) : Covers lo hi (xs ++ ys) (gs ++ hs) := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact ⟨(h.1 x hm).1,(h.1 x hm).2.trans_le h₂⟩
    exact ⟨h₁.trans (g.1 x hm).1,(g.1 x hm).2⟩
  intro x hx y hy he
  have hk := Parity.lower_link he.left he.right he.joint
  rcases List.mem_append.mp hx with hu | hu <;> rcases List.mem_append.mp hy with hv | hv
  · obtain ⟨p,hp,ha⟩ := h.2 x hu y hv he
    exact ⟨p,List.mem_append_left _ hp,ha⟩
  · exact ((h.1 x hu).2.not_ge (hk.symm ▸ (g.1 y hv).1)).elim
  · exact ((h.1 y hv).2.not_ge (hk ▸ (g.1 x hu).1)).elim
  obtain ⟨p,hp,ha⟩ := g.2 x hu y hv he
  exact ⟨p,List.mem_append_right _ hp,ha⟩

private theorem swapped {m : ℕ} [NeZero m] {F G : Frame 5 m} (h : Matches False F G) :
    Matches False G F := by
  refine ⟨h.right,h.left,?_⟩
  intro j k d e he
  rw [add_comm, h.linked j k d e he, add_comm]

theorem swap {x y : ℕ} (h : Parity.Continues x y) : Parity.Continues y x := by
  obtain ⟨F,G,hf,hg,hx,hy⟩ := h
  exact ⟨G,F,swapped hf,swapped hg,hy,hx⟩

theorem eligible_swap {x y : ℕ} (h : Parity.Eligible x y) : Parity.Eligible y x := by
  refine ⟨h.right,h.left,?_,?_,fun k hk ha => h.extra.2 k hk ha.symm⟩
  · intro j k d e he
    rw [add_comm, h.joint j k d e he, add_comm]
  intro d hd
  rw [add_comm (stock (Parity.read y) d), add_comm (stock (Parity.read y) (-d))]
  exact h.extra.1 d hd

/-- A panel needs a finer comparison if its two sides have a joint refinement. -/
@[expose]
def Open (g : Group) : Prop :=
  ∃ x ∈ g.1, ∃ y ∈ g.2, Parity.Eligible x y ∧ Parity.Continues x y

theorem of_closed (h : Covers lo hi Parity.reports.flatten gs) (hn : ∀ g ∈ gs, ¬ Open g) :
    Exclusion False Restricted := by
  intro F G hf
  obtain ⟨x,hx,y,hy,he,hc⟩ := Parity.normalized hf
  obtain ⟨g,hg,ha⟩ := h.2 x hx y hy he
  apply hn g hg
  rcases ha with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact ⟨x,hx,y,hy,he,hc⟩
  exact ⟨y,hy,x,hx,eligible_swap he,swap hc⟩

end ConductorDescent.Pentagon.Panels
