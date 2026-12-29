module

public import BHT11DirectWeight
public import BHT11DirectTests

public section

noncomputable section
namespace BHT11Direct

variable {q : ℕ} {ζ : ℂ}

/-- Along the chosen line every value is the next value times the prescribed edge phase. -/
@[expose] def Follows (ζ : ℂ) (a b u : (ZMod q)ˣ) (ℓ : ZMod q) (Y : ZMod q → ℂ) : Prop :=
  ∀ v, Y v = phase ζ (edge a b u v (line a b ℓ v)) * Y (v+jump b u)

private theorem extend_one (law : RootLaw q ζ) (a b u : (ZMod q)ˣ) (ℓ : ZMod q)
    (Y : ZMod q → ℂ) (sol : Follows ζ a b u ℓ Y) (s v d : ZMod q)
    (hv : Y s = phase ζ d * Y v) :
    Y s = phase ζ (d + edge a b u v (line a b ℓ v)) * Y (v+jump b u) := by
  calc
    _ = phase ζ d * Y v := hv
    _ = _ := by rw [sol v, law.plus, mul_assoc]

private theorem paths (law : RootLaw q ζ) (a b u : (ZMod q)ˣ) (ℓ : ZMod q)
    (Y : ZMod q → ℂ) (sol : Follows ζ a b u ℓ Y) (s : ZMod q) (n : ℕ) :
    ∃ d : ZMod q, Y s = phase ζ d * Y (patrol b u s (n : ZMod q)) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [law.at_zero, one_mul, Nat.cast_zero]
    change Y s = Y (s + jump b u * 0)
    rw [mul_zero, add_zero]
  | succ n ih =>
    obtain ⟨d,h⟩ := ih
    rw [Nat.cast_succ, patrol_step]
    exact ⟨_,extend_one law a b u ℓ Y sol s _ d h⟩

variable [NeZero q]

theorem forced (law : RootLaw q ζ)
    (faith : Function.Injective (fun v : ZMod q => phase ζ v))
    (liftNat : ∀ t : ZMod q, ∃ n : ℕ, (n : ZMod q) = t)
    (a b u : (ZMod q)ˣ) (ℓ : ZMod q) (Y : ZMod q → ℂ)
    (sol : Follows ζ a b u ℓ Y) (s : ZMod q) (hs : Y s ≠ 0) :
    total a b u ℓ s = 0 := by
  have reaches (v : ZMod q) : ∃ d : ZMod q, Y s = phase ζ d * Y v := by
    obtain ⟨t,ht⟩ := (patrol b u s).surjective v
    obtain ⟨n,hn⟩ := liftNat t
    have e := paths law a b u ℓ Y sol s n
    rw [hn,ht] at e
    exact e
  let f (v : ZMod q) := Classical.choose (reaches v)
  have hf (v : ZMod q) : Y s = phase ζ (f v) * Y v :=
    Classical.choose_spec (reaches v)
  have nz (v : ZMod q) : Y v ≠ 0 := by
    intro h
    apply hs
    exact (hf v).trans (by rw [h,mul_zero])
  have step (v : ZMod q) :
      f (v+jump b u) = f v + edge a b u v (line a b ℓ v) := by
    apply faith
    apply mul_right_cancel₀ (nz (v+jump b u))
    exact (hf _).symm.trans (extend_one law a b u ℓ Y sol s v (f v) (hf v))
  let move : Equiv.Perm (ZMod q) :=
    ⟨fun v => v+jump b u, fun v => v-jump b u,
      fun v => add_sub_cancel_right v _, fun v => sub_add_cancel v _⟩
  have eq : (∑ v, f (v+jump b u)) = ∑ v, f v := Equiv.sum_comp move f
  simp only [step, Finset.sum_add_distrib] at eq
  have sum : (∑ v, edge a b u v (line a b ℓ v)) = 0 :=
    add_left_cancel (eq.trans (add_zero _).symm)
  exact (Equiv.sum_comp (patrol b u s) (fun v => edge a b u v (line a b ℓ v))).trans sum

omit [NeZero q] in
theorem flat_line (law : RootLaw q ζ) (a b u : (ZMod q)ˣ) (ℓ : ZMod q)
    (h : ClearLine a u ℓ) : Follows ζ a b u ℓ (fun _ => 1) := by
  intro v
  rw [pointwise a b u ℓ v h, law.at_zero, one_mul]

theorem joint_survives (law : RootLaw q ζ)
    (faith : Function.Injective (fun v : ZMod q => phase ζ v))
    (liftNat : ∀ t : ZMod q, ∃ n : ℕ, (n : ZMod q) = t)
    (two : (2 : ZMod q) ≠ 0) (a b : (ZMod q)ˣ) (ℓ : ZMod q) :
    (∃ Y : ZMod q → ℂ, (∀ u, Follows ζ a b u ℓ Y) ∧ ∃ s, Y s ≠ 0) ↔
      ℓ ≠ 0 ∧ ∀ v : (ZMod q)ˣ, ℓ ≠ (v : ZMod q) ∧ ℓ ≠ -(v : ZMod q) := by
  constructor
  · rintro ⟨Y,h,s,hs⟩
    exact (joint_zero two a b ℓ s).mp fun u => forced law faith liftNat a b u ℓ Y (h u) s hs
  · intro h
    have e := (joint_zero two a b ℓ 0).mpr h
    exact ⟨fun _ => 1,fun u =>
      flat_line law a b u ℓ ((total_zero two a b u ℓ 0).mp (e u)),0,one_ne_zero⟩

end BHT11Direct
