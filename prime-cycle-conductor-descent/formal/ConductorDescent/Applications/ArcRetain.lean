module

public import ConductorDescent.Applications.ArcCoverage
public import ConductorDescent.Applications.PentagonWindow

/-!
# Retaining matched representatives

The independent flags drop out of all parity differences.
The common rotation can be undone on both rows at once.
The representatives of any matched pair are therefore among
the opposite keys in the comparison.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Comparison by the two signs of the twelve components. -/
@[expose]
def test : Scan.Test where
  admits := Admits
  left x := key (read x) false
  right x := key (read x) true
  zone x := lower (read x)
  active _ := True
  emit x := x

/-- A parity match after removing the common rotation and both sets of flags. -/
@[expose]
def Survives (xs : List ℕ) : Prop :=
  ∀ F G, Good F → Good G → Linked F G →
    ∃ x ∈ xs, ∃ y ∈ xs, Good (read x) ∧ Good (read y) ∧ Linked (read x) (read y) ∧
      ∃ a < 10, ∃ u t v w, image a u t (read x) = F ∧ image a v w (read y) = G

private theorem undo {F G : Row} {a : ℕ} {u t v w : Bool} (ha : a < 10)
    (h : Linked (image a u t F) (image a v w G)) : Linked F G := by
  have hm := link_spin (20-a) h
  rw [image, image, spin_add, spin_add, show 20-a+a = 20 by omega, spin_period,
    spin_period] at hm
  simpa only [Linked, charge_shift] using hm

private theorem paired {x y : ℕ} (hf : Good (read x)) (hg : Good (read y))
    (h : Linked (read x) (read y)) : Scan.Match test x y :=
  ⟨key_link hf hg h false, key_link hf hg h true, lower_link hf hg h, Or.inl trivial⟩

theorem retained {xs : List ℕ} (S : Finset ℕ) (hS : ∀ x ∈ S, Admits x)
    (hc : ∑ x ∈ S, mass x = 17840040)
    (hm : ∀ x ∈ S, ∀ y ∈ S, Scan.Match test x y → x ∈ xs) : Survives xs := by
  intro F G hf hg h
  obtain ⟨x,hx,p,hp,rfl⟩ := cover S hS hc hf
  obtain ⟨y,hy,q,hq,rfl⟩ := cover S hS hc hg
  have h₁ := (hS x hx).2
  have h₂ := (hS y hy).2
  have ha := aligned h₁ h₂ hp.1 hq.1
    (u := p.2.1) (t := p.2.2) (v := q.2.1) (w := q.2.2) (agree hf hg h)
  have hl : p.1 < 10 := hp.1.trans_le (span_le _)
  simp only [copy, ← ha] at h
  have hu := undo hl h
  have hv := paired h₁.good h₂.good hu
  have hw : Scan.Match test y x := ⟨hv.right.symm,hv.left.symm,hv.zone.symm,hv.active.symm⟩
  refine ⟨x,hm x hx y hy hv,y,hm y hy x hx hw,h₁.good,h₂.good,hu,p.1,hl,p.2.1,p.2.2,
    q.2.1,q.2.2,rfl,?_⟩
  rw [copy, ha]

end ConductorDescent.Pentagon.Parity
