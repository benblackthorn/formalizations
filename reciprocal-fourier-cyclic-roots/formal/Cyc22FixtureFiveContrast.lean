module

public import Cyc22FixtureFiveColumn

public section

/- One balanced integral test. It is a necessary consequence of
the ten integral coordinates being zero. No radix converse is used. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Eleven times one power of forty less the full geometric sum. -/
@[expose]
def contrast (t : F) : ℤ := 11*40^t.val - (40^11-1)/39

private theorem balanced :
    (∑ i : D, contrast (i.val:F)) + contrast ((10:ℕ):F) = 0 := by decide

variable {K : Type} [Field K] [CharZero K] {W : K}

theorem contrast_zero (hw : IsPrimitiveRoot W 11) {N : Finset F} {x y z : F}
    (h : folded (wave W) spike N x y z = 0) :
    folded contrast spike N x y z = 0 := by
  have hz := transfer hw spike N x y z h (fun t => contrast (t:F)) balanced
  have reduce : (fun t : F => contrast (t.val:F)) = contrast := by
    funext t
    rw [show (t.val:F)=t from (by decide : ∀ i : F, (i.val:F)=i) t]
  rw [reduce] at hz
  exact hz

omit [CharZero K] in
theorem folded_scale (hw : IsPrimitiveRoot W 11) {a : F} (ha : a≠0)
    (N : Finset F) (x y z : F) :
    folded (wave (wave W a)) spike N x y z = folded (wave W) spike N (a*x) (a*y) (a*z) := by
  have mix (i j k n : F) : pair (wave (wave W a)) i j k n =
      pair (wave W) (a*i) (a*j) (a*k) n := by
    have act (s t : F) : a*(s-t+k*n)=a*s-a*t+a*k*n := by ring
    rw [pair,pair,wave_mul hw,wave_mul hw,act,act]
  have same (u : F) : spike (a*u)=spike u := by simp [spike,ha]
  simp only [folded,cycleSum,mix,same]

omit [CharZero K] in
theorem folded_rotate (N : Finset F) (x y z : F) :
    folded (wave W) spike N y z x = folded (wave W) spike N x y z := by
  have rotate (n : F) :
      cycleSum (wave W) y z x n = cycleSum (wave W) x y z n := by
    unfold cycleSum
    ring
  simp only [folded,rotate]
  ring

/-- Reference omitted triple at two, three and four. -/
@[expose]
def firstH : Finset F := {2,3,4}
/-- Outer progression triple at three, four and five. -/
@[expose]
def outerH : Finset F := {3,4,5}
/-- Skew omitted triple at six, seven and ten. -/
@[expose]
def skewH : Finset F := {6,7,10}

/-- H is the missing set of the actual prototype, R consists of
the original missing row keys after subtracting the singleton. -/
@[expose]
def Triple (H R : Finset F) : Prop :=
  ∃ a : F, a≠0 ∧ R = H.image (fun t => a*t)

/-- Permitted combinations of a four-set and a triple type. -/
@[expose]
def Allowed (N R : Finset F) : Prop :=
  (N=firstN ∧ Triple firstH R) ∨
    ((N=plusN ∨ N=minusN) ∧ (Triple outerH R ∨ Triple skewH R))

theorem Triple.scale {H R : Finset F} (h : Triple H R) {u : F} (hu : u≠0) :
    Triple H (R.image (fun t => u*t)) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨u*a,mul_ne_zero hu ha,?_⟩
  rw [Finset.image_image]
  exact congrArg (fun f : F → F => H.image f) (funext fun t => (mul_assoc u a t).symm)

theorem Allowed.scale {N R : Finset F} (h : Allowed N R) {u : F} (hu : u≠0) :
    Allowed N (R.image (fun t => u*t)) := by
  rcases h with ⟨n,s⟩|⟨n,s|s⟩
  · exact Or.inl ⟨n,s.scale hu⟩
  · exact Or.inr ⟨n,Or.inl (s.scale hu)⟩
  · exact Or.inr ⟨n,Or.inr (s.scale hu)⟩

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
