module

public import ConductorDescent.Census24.OddMoments
public import ConductorDescent.Applications.CensusMoves

/-!
# Changing the time coordinates in the first moments

Independent translations and a common dilation permute the
summands in the row and lag equations.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {w : Census.Word} {p : Census.Words} {a : Assignment q}

private theorem Marked.pre (h : Marked w a) (e : Equiv.Perm (ZMod 24)) :
    Marked (w ∘ e) (a ∘ e) := by
  have he (d : ZMod 5) : subtotal (w ∘ e) (a ∘ e) d = subtotal w a d :=
    Equiv.sum_comp e (fun i => if w i = d then a i else 0)
  refine ⟨fun d f => by rw [he, he, h.flat],fun d hd => ?_⟩
  obtain ⟨i,hi,ha⟩ := h.mark d hd
  exact ⟨e.symm i,by simp only [Function.comp_apply,e.apply_symm_apply,hi,ha,and_self]⟩

private theorem under (w : Census.Word) (a : Assignment q) (e : Equiv.Perm (ZMod 24))
    {t s : ZMod 24} (he : ∀ i, e (i+t) = e i+s) (d : ZMod 5) :
    moment (w ∘ e) (a ∘ e) t d = moment w a s d := by
  simp only [moment, Function.comp_apply, he]
  exact Equiv.sum_comp e (fun i => if w (i+s) - w i = d then a (i+s) - a i else 0)

private theorem no_labels {a : Assignment q} {e : Equiv.Perm (ZMod 24)}
    (h : a ∘ e = 0) : a = 0 := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun h j

theorem Exact.translate (h : Exact q p) (u v : ZMod 24) :
    Exact q (Census.translate u v p) := by
  intro a b hab
  let e := Equiv.addRight (-u)
  let f := Equiv.addRight (-v)
  have hi (w : Census.Word) (x : ZMod 24) :
      Census.shift x w ∘ Equiv.addRight (-x) = w := by
    funext i
    simp [Census.shift, add_assoc]
  have hu : (Census.translate u v p).1 ∘ e = p.1 := hi p.1 u
  have hv : (Census.translate u v p).2 ∘ f = p.2 := hi p.2 v
  have hj : Fits p (a ∘ e) (b ∘ f) := by
    refine ⟨hu ▸ hab.left.pre e,hv ▸ hab.right.pre f,fun t d => ?_⟩
    rw [← hu, ← hv, under _ _ e (s := t) (by intro i; exact add_right_comm i t _),
      under _ _ f (s := t) (by intro i; exact add_right_comm i t _)]
    exact hab.pooled t d
  obtain ⟨ha,hb⟩ := h _ _ hj
  exact ⟨no_labels ha,no_labels hb⟩

theorem Exact.dilate (h : Exact q p) {m : ZMod 24} (hm : m*m = 1) :
    Exact q (Census.dilate m p) := by
  intro a b hab
  have invol : Function.Involutive (m * ·) := fun i => by
    change m*(m*i) = i
    rw [← mul_assoc, hm, one_mul]
  let e := invol.toPerm
  have hi (w : Census.Word) : (fun i => w (m*i)) ∘ e = w := by
    funext i
    exact congrArg w (invol i)
  have hu : (Census.dilate m p).1 ∘ e = p.1 := hi p.1
  have hv : (Census.dilate m p).2 ∘ e = p.2 := hi p.2
  have hj : Fits p (a ∘ e) (b ∘ e) := by
    refine ⟨hu ▸ hab.left.pre e,hv ▸ hab.right.pre e,fun t d => ?_⟩
    rw [← hu, ← hv, under _ _ e (s := m*t) (fun i => mul_add m i t),
      under _ _ e (s := m*t) (fun i => mul_add m i t)]
    exact hab.pooled _ _
  obtain ⟨ha,hb⟩ := h _ _ hj
  exact ⟨no_labels ha,no_labels hb⟩

end ConductorDescent.Census24.OddLabels
