module

public import Order25OrbitDigitFlip
public import Order25LabelsDigitHead

public section

/- Apply the inverse-column calculation to the flipped read as well.
   Centered column differences and two row tests recover the signed law. -/
namespace LegendrePairs.QuinticTranslation.DigitSix.Placement

open LegendrePairs.QuinticTranslation.LabelGuard (Reads)
open Support

/-- The coefficient of s²k² in the selected representative. -/
@[expose]
def alpha (n : Fin 6) : F := (code n).1
/-- The coefficient of s³k² in the selected representative. -/
@[expose]
def beta (n : Fin 6) : F := (code n).2.1
/-- The coefficient of s²k³ in the selected representative. -/
@[expose]
def gamma (n : Fin 6) : F := (code n).2.2

/-- The second difference in the column variable with step q for the terms s²k²(a + bs). -/
def swing (a b q s : F) : F := 2*q^2*s^2*(a+b*s)

private theorem recover_terms (a b x y l c q B C : F)
    (h : ∀ s : F, swing x y 1 s =
      (l*s+c)*B + swing a b q (l*s+c) + C) :
    x = l^2*q^2*(a+3*b*c) ∧ y = l^3*q^2*b := by
  have h2 : 4*x = 4*(l^2*q^2*(a+3*b*c)) := by
    calc
      _ = swing x y 1 1 + swing x y 1 (-1) - 2*swing x y 1 0 := by
        unfold swing
        ring
      _ = _ := by
        rw [h 1,h (-1),h 0]
        unfold swing
        ring
  have h3 : 12*y = 12*(l^3*q^2*b) := by
    calc
      _ = swing x y 1 2 - 3*swing x y 1 1 + 3*swing x y 1 0 - swing x y 1 (-1) := by
        unfold swing
        ring
      _ = _ := by
        rw [h 2,h 1,h 0,h (-1)]
        unfold swing
        ring
  exact ⟨(show ∀ r t : F, 4*r=4*t → r=t by decide) _ _ h2,
    (show ∀ r t : F, 12*r=12*t → r=t by decide) _ _ h3⟩

/-- The label opposite (1,0) used for the centered second difference. -/
abbrev back : Point := (-1,0)

variable {R S : Axis} {f g : Point → F} {n m : Fin 6}

theorem flipped (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) :
    Reads ⟨S,R,g,f⟩ (member (mirror n)) (member (mirror m)) := by
  intro i j
  have r : member m j i = member n (R j) (S i)+f j+g i := h j i
  change member (mirror m) i j=member (mirror n) (S i) (R j)+g i+f j
  rw [mirror_cell,mirror_cell,r]
  ring

theorem coefficients (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) {l c q d : F}
    (row : ∀ i : Point, (R i).1=l*i.1+c)
    (col : ∀ j : Point, (S j).1=q*j.1+d) :
    alpha m = l^2*q^2*(alpha n + 3*gamma n*d + 3*beta n*c) ∧
    beta m = l^3*q^2*beta n := by
  let B := (S u).2+(S back).2-2*(S o).2
  let C := g u+g back-2*g o
  apply recover_terms (alpha n+3*gamma n*d) (beta n) (alpha m) (beta m) l c q B C
  intro s
  have read (j : Point) :
      member m (s,0) j=member n (R (s,0)) (S j)+f (s,0)+g j := h _ _
  calc
    _ = member m (s,0) u + member m (s,0) back - 2*member m (s,0) o := by
      simp only [swing,alpha,beta,member]
      ring
    _ = _ := by
      rw [read u,read back,read o]
      unfold member
      rw [row (s,0),col u,col back,col o]
      simp only [B,C,swing,alpha,beta,gamma,u,back,o]
      ring

theorem signed (h : Reads ⟨R,S,f,g⟩ (member n) (member m)) (hn : n≠0) :
    ∃ l q c d : F, l≠0 ∧ q≠0 ∧
      alpha m = l^2*q^2*(alpha n + 3*gamma n*d + 3*beta n*c) ∧
      beta m = l^3*q^2*beta n ∧ gamma m = q^3*l^2*gamma n := by
  have ht := (show ∀ k : Fin 6, k≠0 → mirror k≠0 by decide) n hn
  obtain ⟨l,c,hl,row⟩ := affine_head h hn
  obtain ⟨q,d,hq,col⟩ := affine_head (flipped h) ht
  have first := coefficients h row col
  have second := (coefficients (flipped h) col row).2
  refine ⟨l,q,c,d,hl,hq,first.1,first.2,?_⟩
  simpa only [beta,mirror_code,gamma] using second

end LegendrePairs.QuinticTranslation.DigitSix.Placement
