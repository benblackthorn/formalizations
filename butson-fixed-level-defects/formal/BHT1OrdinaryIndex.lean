module

public import BHT1IndexTransfer
public import BHT1PhysicalRates

public section

/- Transport the actual paired index. The first direction of the
   all-powers test needs only the index limit and eventual positivity;
   the reverse direction uses equality of the actual fixed spaces. -/
namespace Butson.TensorScale.Literal

open Filter
open scoped Topology
open Butson.SheetMeasure.Physical (Balanced)

variable {I : Type} [Fintype I] [DecidableEq I]
  {G : Type*} [Group G]

/-- Inverse-index limits and equality criteria before and after dephasing. -/
@[expose] def Indexed (C : Subgroup G) (H : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) : Prop :=
  let X := full Complex.ofRealHom H
  let Y := full (Rat.castHom ℂ) H
  let X' := primed Complex.ofRealHom H a
  let Y' := primed (Rat.castHom ℂ) H a
  (∀ r, 0 < X r) ∧ (∀ᶠ r in atTop, 0 < X' r) ∧
  Tendsto (fun r => Y r / X r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
  Tendsto (fun r => Y' r / X' r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
  ((∀ r : ℕ, 0 < r → X r = Y r) ↔ C = ⊤) ∧
  ((∀ r : ℕ, 0 < r → X' r = Y' r) ↔ C = ⊤)

theorem anchor_free {K : Type} [Field K] (σ : K →+* ℂ) {H : Matrix I I ℂ}
    (h : Balanced H) (a d : ∀ r : ℕ, Fin r → I) :
    primed σ H a = primed σ H d :=
  (cut_read σ h a).trans (cut_read σ h d).symm

private theorem full_positive {H : Matrix I I ℂ} (h : Balanced H)
    (hn : 2 ≤ Fintype.card I) (d : ∀ r : ℕ, Fin r → I) (r : ℕ) :
    0 < full Complex.ofRealHom H r := by
  have nonneg : 0 ≤ primed Complex.ofRealHom H d r := Nat.cast_nonneg _
  rw [cut_read Complex.ofRealHom h d] at nonneg
  change 0 ≤ full Complex.ofRealHom H r - gauge (Fintype.card I) r at nonneg
  have one : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (Nat.le_trans (by decide : (1 : ℕ) ≤ 2) hn)
  have small : 0 < gauge (Fintype.card I) r := by
    unfold gauge
    linarith only [one_le_pow₀ (n := r) one]
  exact small.trans_le (sub_nonneg.mp nonneg)

variable [Nonempty I] {q : ℕ} [NeZero q] {ξ : ℂ}

theorem ordinary_index (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ξ q)
    (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H) (hn : 2 ≤ Fintype.card I)
    (a : ∀ r : ℕ, Fin r → I × I) (d : ∀ r : ℕ, Fin r → I)
    {c g : ℕ} {b : ℝ} (hb : 0 < b)
    (p : Sharp (pair H) a c g b) (o : Sharp H d c g ((2 : ℝ)^delta c g * b))
    (ip : Indexed (cyclic H hz ht h) (pair H) a) :
    Indexed (cyclic H hz ht h) H d := by
  let C := cyclic H hz ht h
  obtain ⟨_,_,pf,pa,_,_⟩ := ip
  obtain ⟨_,fp,ap⟩ := p
  obtain ⟨live,fo,ao⟩ := o
  have lf := transfer_index hb fp fo pf
  have la := transfer_index hb ap ao pa
  have fullTop (top : C = ⊤) (r : ℕ) :
      full Complex.ofRealHom H r = full (Rat.castHom ℂ) H r := by
    obtain ⟨x,y⟩ := ordinary_ranks H hz ht h
    rw [x,y]
    exact Index.top_ranks C (action H hz ht h) top r
  have pos := full_positive h hn d
  have pos' : ∀ᶠ r in atTop, 0 < primed Complex.ofRealHom H d r :=
    live.mono fun _ hr => hr.2
  refine ⟨pos,pos',lf,la,⟨Index.all_forces C lf (Eventually.of_forall pos),?_⟩,
    ⟨Index.all_forces C la pos',?_⟩⟩
  · exact fun top r _ => fullTop top r
  intro top r _
  rw [cut_read Complex.ofRealHom h d,cut_read (Rat.castHom ℂ) h d,cut,cut,fullTop top r]

end Butson.TensorScale.Literal
