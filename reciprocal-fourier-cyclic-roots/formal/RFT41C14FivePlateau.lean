module

public import RFT41C14FiveInverse

public section

/- Remove the target hole by a translation at the level of coefficients, not by any choice of a
representative mask. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Five
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four

variable {q ψ : ℂ} {X Y M : Finset I} {h n : I}

/-- Two disjoint triples with exactly the prescribed residue missing. -/
structure Twins (X Y : Finset I) (h : I) : Prop where
  x3 : X.card=3
  y3 : Y.card=3
  sep : Disjoint X Y
  hole : (X ∪ Y)ᶜ={h}

theorem Twins.six (w : Twins X Y h) : (X ∪ Y).card=6 := by
  rw [Finset.card_union_of_disjoint w.sep,w.x3,w.y3]

theorem Twins.miss (w : Twins X Y h) : h ∉ X ∧ h ∉ Y := by
  have e : h ∉ X ∪ Y := Finset.mem_compl.mp (by rw [w.hole]; simp)
  exact ⟨fun a => e (Finset.mem_union.mpr (.inl a)),
    fun a => e (Finset.mem_union.mpr (.inr a))⟩

theorem Twins.split {R : Type} [AddCommMonoid R] (w : Twins X Y h) (f : I → R) :
    (∑ x : I, f x)= f h + ((∑ x ∈ X, f x) + ∑ x ∈ Y, f x) := by
  have cover : (Finset.univ : Finset I)=insert h (X ∪ Y) := by
    ext i
    rw [Finset.mem_insert]
    constructor
    · intro _
      by_cases hi : i ∈ X ∪ Y
      · exact Or.inr hi
      · have a := Finset.mem_compl.mpr hi
        rw [w.hole] at a
        exact Or.inl (Finset.mem_singleton.mp a)
    · intro _; exact Finset.mem_univ _
  have miss : h ∉ X ∪ Y := Finset.mem_compl.mp (by rw [w.hole]; simp)
  rw [cover,Finset.sum_insert miss,Finset.sum_union w.sep]

/-- Sum of a function at translated and scaled positions of the subset. -/
@[expose] def part {R : Type} [CommRing R] (f : I → R) (h z : I) (T : Finset I) :=
  ∑ x ∈ T, f ((x-h)*z)

/-- Difference of the two shifted and scaled subset sums. -/
@[expose] def skew {R : Type} [CommRing R] (f : I → R) (h z : I) (X Y : Finset I) :=
  part f h z X - part f h z Y

/-- The wave difference is constant on the omitted frequencies. -/
@[expose] def Plateau (ψ : ℂ) (X Y M : Finset I) (h n : I) : Prop :=
  ∃ c : ℂ, ∀ i ∈ Mᶜ, skew (wave ψ) h (n-i) X Y=c

private theorem shift_sum (hp : IsPrimitiveRoot ψ 7) (h n i : I)
    (T : Finset I) (H : I → ℂ) (a : ℂ) (e : ∀ t ∈ T, H t=a*wave ψ (n*t)) :
    (∑ t ∈ T, H t * wave ψ (t*(-i))) =
      a*wave ψ (n*h)*wave ψ (h*(-i))*part (wave ψ) h (n-i) T := by
  rw [part,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [e t ht,mul_assoc,← join hp,mul_assoc,← join hp,mul_assoc,← join hp,
    show n*t+t*(-i)=n*h+(h*(-i)+(t-h)*(n-i)) by ring]

private theorem omitted_iff (hp : IsPrimitiveRoot ψ 7) (w : Twins X Y h)
    {d : ℂ} {H : I → ℂ} (im : Imposed ψ X Y n d H) (i : I) :
    reverseWave ψ H i=0 ↔ H h=d*wave ψ (n*h)*skew (wave ψ) h (n-i) X Y := by
  rw [reverseWave,rowSum,w.split (fun x => H x * wave ψ (x*(-i))),
    shift_sum hp h n i X H (-d) im.1,shift_sum hp h n i Y H d im.2,skew]
  constructor
  · intro e
    apply mul_right_cancel₀ (wave_ne hp (h*(-i)))
    linear_combination e
  · intro e
    linear_combination wave ψ (h*(-i))*e

/-- The free value H(h) is eliminated exactly. Necessity divides by
a nonzero short coefficient times a wave; the inverse simply sets
that short coefficient to one before the factor-seven synthesis. -/
theorem plateau_iff (hq : IsPrimitiveRoot q 14) (m4 : M.card=4)
    (w : Twins X Y h) (n : I) :
    Signed (-q) M {n} X Y ↔ Plateau (-q) X Y M h n := by
  have hp := seven_root hq
  rw [spectral_iff hq m4 w.six]
  constructor
  · rintro ⟨d,H,nz,im,off⟩
    refine ⟨H h/(d*wave (-q) (n*h)),?_⟩
    intro i hi
    apply (eq_div_iff (mul_ne_zero nz (wave_ne hp (n*h)))).mpr
    rw [mul_comm]
    exact ((omitted_iff hp w im i).mp (off i hi)).symm
  · rintro ⟨c,van⟩
    let H := fun t => if t ∈ X then -wave (-q) (n*t) else
      if t ∈ Y then wave (-q) (n*t) else wave (-q) (n*h)*c
    have im : Imposed (-q) X Y n 1 H := by
      constructor
      · intro t ht
        simp [H,ht]
      · intro t ht
        have no : t ∉ X := fun u => Finset.disjoint_left.mp w.sep u ht
        simp [H,no,ht]
    refine ⟨1,H,one_ne_zero,im,?_⟩
    intro i hi
    rw [omitted_iff hp w im,van i hi,one_mul]
    simp [H,w.miss.1,w.miss.2]

end RF.T41.Fourteen.Rows.Five
