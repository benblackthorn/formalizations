module

public import ConductorDescent.Census24.OddTrial
import Mathlib.Algebra.Field.ZMod

/-!
# Changing the order of the slots and scaling all labels

A nonzero common multiplier acts on the two label lists. The
projected digit of every site stays fixed.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {xs ys zs ws : Slots q} {u v : Word q}

theorem Trial.permute (h : Trial xs ys) (ha : xs.Perm zs) (hb : ys.Perm ws) : Trial zs ws := by
  obtain ⟨x,hx,hn⟩ := h.active
  obtain ⟨u,v,hu,hv,hp,hm,hk⟩ := h.realized
  have hr := ha.append hb
  refine ⟨⟨x,hr.mem_iff.mp hx,hn⟩,?_,u,v,hu,hv,hp,
    ⟨ha.length_eq.symm.trans hm.length,?_⟩,⟨hb.length_eq.symm.trans hk.length,?_⟩⟩
  · intro d hd
    rw [← hr.count_eq, ← hr.count_eq]
    exact h.paired d hd
  · exact fun d => (ha.count_eq d).symm.trans (hm.count _)
  exact fun d => (hb.count_eq d).symm.trans (hk.count _)

variable [NeZero q]

theorem Listed.change (h : Listed u xs) (hq : q.Coprime 5) (hu : Complete u) (hv : Complete v)
    {f : ZMod q → ZMod q} (hf : Function.Injective f) (hz : f 0 = 0)
    (hs : ∀ x : ZMod q, (sites v (f x)).card = (sites u x).card) : Listed v (xs.map f) := by
  refine ⟨by simpa using h.length, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective hf y
  have hm : mark (f x) = mark x := by
    have he : f x = f 0 ↔ x = 0 := hf.eq_iff
    rw [hz] at he
    simp only [mark, he]
  have hc := count_sites hq hv (f x)
  rw [hs, hm, count_sites hq hu] at hc
  rw [List.count_map_of_injective _ _ hf, h.count]
  omega

private theorem scaled (hq : q.Coprime 5) (hu : Complete u) (ha : Listed u xs)
    {f : ZMod q → ZMod q} (hf : Function.Injective f) (hz : f 0 = 0) :
    Listed (lift hq f ∘ u) (xs.map f) := by
  refine ha.change hq hu ((transfer hq hq hz).complete hu) hf hz ?_
  intro x
  exact card_equiv (Equiv.refl _) fun i => by
    simp only [mem_sites, Function.comp_apply, lift_label, hf.eq_iff, Equiv.refl_apply]

variable [Fact q.Prime]

theorem Trial.scale (h : Trial xs ys) (hq : q.Coprime 5) {d : ZMod q} (hd : d ≠ 0) :
    Trial (xs.map (d * ·)) (ys.map (d * ·)) := by
  obtain ⟨x,hx,hn⟩ := h.active
  obtain ⟨u,v,hu,hv,hp,ha,hb⟩ := h.realized
  have hf := mul_right_injective₀ hd
  have hz : (fun a => d*a) 0 = 0 := mul_zero _
  have ht := transfer hq hq hz
  refine ⟨⟨d*x,?_,mul_ne_zero hd hn⟩,?_,_,_,ht.complete hu,ht.complete hv,?_,
    scaled hq hu ha hf hz,scaled hq hv hb hf hz⟩
  · rw [← List.map_append]
    exact List.mem_map_of_mem hx
  · intro a ha
    obtain ⟨b,rfl⟩ := Finite.surjective_of_injective hf a
    rw [← List.map_append, ← mul_neg, List.count_map_of_injective _ _ hf,
      List.count_map_of_injective _ _ hf]
    exact h.paired _ fun he => ha (by rw [he]; exact hz)
  exact ht.pooled hp (respects fun _ _ => mul_sub _ _ _)
    (respects fun _ _ => mul_sub _ _ _)

end ConductorDescent.Census24.OddLabels
