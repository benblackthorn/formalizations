module

public import RFT41C14SixFiveCount

public section

/- Bind exactly one sign-sensitive classification, in its unordered missing-frequency
coordinates. No assumption that the direction existence statement itself gives nullity one. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.SixTally
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five RF.T41.Fourteen.Rows.Capacity
open scoped Classical

variable {q : ℂ} {U V : Side} {r k : Bool} {X Y M N : Finset I}

theorem coordinates (p : N.card=2) :
    ∃ c d : I, d≠0 ∧ N={c+d,c-d} := by
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp p
  have sum := mid_eq N
  rw [pair_total ab e] at sum
  have w : mid N-(a-mid N)=b := by linear_combination sum
  refine ⟨mid N,a-mid N,?_,?_⟩
  · intro z
    apply ab
    linear_combination 2*z+sum
  · rw [show mid N+(a-mid N)=a by ring,w]
    exact e

private theorem lift_gate {f : Finset I → I} {G : Gate} {w : I}
    {places : I → I → Finset I}
    (row : ∀ h, total Y=w*h ↔ h=f Y)
    (col : ∀ c d : I, Mᶜ={c+d,c-d} → G Mᶜ=places c d)
    (sep : Disjoint X Y) (m : M.card=5) :
    (∃ h i j c d : I, (X∪Y)ᶜ={h} ∧ total Y=w*h ∧
      Mᶜ={i,j} ∧ i=c+d ∧ j=c-d ∧ N ⊆ places c d) ↔
      centred f X Y ∧ sent G M N := by
  rw [row_iff row sep,sent]
  constructor
  · rintro ⟨h,i,j,c,d,hole,sum,t,ei,ej,inc⟩
    rw [ei,ej] at t
    exact ⟨⟨h,hole,sum⟩,by rw [col c d t]; exact inc⟩
  · rintro ⟨⟨h,hole,sum⟩,inc⟩
    obtain ⟨c,d,_,t⟩ := coordinates ((Seven.two_missing M).mp m)
    rw [col c d t] at inc
    exact ⟨h,c+d,c-d,c,d,hole,sum,t,rfl,rfl,inc⟩

/-- The entire pointwise receiver in the original phase convention. -/
theorem FiveKey.of_signed (cut : ∀ X Y M N : Finset I,
    X.card+Y.card=6 → 2≤Y.card → Y.card≤3 → Disjoint X Y →
    M.card=5 → N.Nonempty →
    (Signed (-q) X Y M N ↔ ∃ h i j c d : I, (X∪Y)ᶜ={h} ∧
      (∑ x ∈ Y,x)=(Y.card:I)*h ∧ Mᶜ={i,j} ∧ i=c+d ∧ j=c-d ∧
      ((Y.card=2 ∧ N ⊆ {c}) ∨ (Y.card=3 ∧ N ⊆ {c+3*d,c-3*d})))) :
    FiveKey q := by
  have short : GateTest q 4 2 1 mid pivot := by
    intro X Y M N x y sep m n
    rw [cut X Y M N (by omega) (by omega) (by omega) sep m
      (Finset.card_pos.mp (by omega))]
    simp only [y,show ((2:ℕ):I)=2 by decide,
      show (2:ℕ)≠3 by decide,false_and,true_and,or_false]
    refine lift_gate (f:=mid) (G:=pivot) (places:=fun c _ => {c}) (w:=2)
      (mid_iff Y) ?_ sep m
    intro c d t
    exact congrArg (fun z : I => ({z}:Finset I)) (mid_shift ((Seven.two_missing M).mp m) t)
  have long (b : ℕ) (pos : 0<b) : GateTest q 3 3 b Five.mean widePair := by
    intro X Y M N x y sep m n
    rw [cut X Y M N (by omega) (by omega) (by omega) sep m
      (Finset.card_pos.mp (by omega))]
    simp only [y,show ((3:ℕ):I)=3 by decide,
      show (3:ℕ)≠2 by decide,false_and,true_and,false_or]
    exact lift_gate (f:=Five.mean) (G:=widePair) (w:=3)
      (places:=fun c d => {c+3*d,c-3*d}) (Five.mean_iff Y)
      (fun c d t => wide_shift ((Seven.two_missing M).mp m) t) sep m
  exact ⟨short,long 1 (by decide),long 2 (by decide)⟩

end RF.T41.Fourteen.Rows.SixTally
