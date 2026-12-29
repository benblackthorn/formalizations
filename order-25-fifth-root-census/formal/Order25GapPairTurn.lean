module

public import Order25GapPairPure
import Order25GapPairPhysical
import Mathlib.Algebra.Field.ZMod

public section

/- A letter d is the outgoing increment in the first row coordinate,
   not the raw incoming Fourier index. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Reset

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Convert a nonzero row increment to the difference of its two permuted labels. -/
@[expose]
def launch (s k : F) (d : NZ) : NZ :=
  ⟨port k (s+d.val)-port k s,sub_ne_zero.mpr (port_ne k (by
    intro e
    exact d.property (add_left_cancel (show s+d.val=s+0 by rw [add_zero]; exact e))))⟩

/-- Recover the nonzero outgoing row increment from the frequency in the permuted coordinate. -/
def jump (s k : F) (r : NZ) : NZ :=
  ⟨port k (port k s+r.val)-s,sub_ne_zero.mpr (by
    intro e
    have v := congrArg (port k) e
    rw [port_involution] at v
    exact r.property (add_left_cancel (show port k s+r.val=port k s+0 by
      rw [add_zero]; exact v)))⟩

theorem launch_jump (s k : F) (r : NZ) : launch s k (jump s k r) = r := by
  apply Subtype.ext
  change port k (s+(port k (port k s+r.val)-s))-port k s = r.val
  rw [show s+(port k (port k s+r.val)-s)=port k (port k s+r.val) by ring,port_involution]
  ring

theorem jump_launch (s k : F) (d : NZ) : jump s k (launch s k d) = d := by
  apply Subtype.ext
  change port k (port k s+(port k (s+d.val)-port k s))-s = d.val
  rw [show port k s+(port k (s+d.val)-port k s)=port k (s+d.val) by ring,port_involution]
  ring

theorem plain_launch (s k : F) (d : NZ) (hk : k ≠ 4) : launch s k d = d := by
  apply Subtype.ext
  change port k (s+d.val)-port k s = d.val
  simp [port,hk]

/-- The increment on the next passage after returning to row a in fibre four. -/
@[expose]
def again (a : F) (d : NZ) : NZ := jump a 4 (launch (a-d.val) 4 d)

theorem raw (a : F) (d : NZ) :
    (again a d).val = port 4 (2*port 4 a-port 4 (a-d.val))-a := by
  change port 4 (port 4 a+(port 4 (a-d.val+d.val)-port 4 (a-d.val)))-a = _
  rw [sub_add_cancel,show port 4 a+(port 4 a-port 4 (a-d.val)) =
    2*port 4 a-port 4 (a-d.val) by ring]

theorem twist (s : F) : port 4 s = 1+(s-1)^3 :=
  (show ∀ t : F, port 4 t = 1+(t-1)^3 by decide) s

theorem central (d : NZ) : again 1 d = d := by
  apply Subtype.ext
  rw [raw]
  have ninth := (show ∀ t : F, (t^3)^3=t by decide) d.val
  simp only [twist]
  rw [show 2*(1+((1:F)-1)^3)-(1+(1-d.val-1)^3)-1=d.val^3 by ring,ninth]
  ring

/-- The return polynomial after normalizing the increment by the displacement from row one. -/
def flip (n : F) : F := (2-(1-n)^3)^3-1

theorem scale (a : F) (d : NZ) (n : F) (e : d.val = n*(a-1)) :
    (again a d).val = flip n * (a-1) := by
  have ninth := (show ∀ t : F, (t^3)^3=t by decide) (a-1)
  rw [raw,e]
  simp only [twist]
  have inside :
      2*(1+(a-1)^3) - (1+(a-n*(a-1)-1)^3) - 1 =
        (a-1)^3 * (2-(1-n)^3) := by ring
  rw [inside,mul_pow,ninth]
  unfold flip
  ring

/-- Distinguish normalized increments 1 and 2 from the pair 3 and 4. -/
def side (n : F) : Bool := if n=1 ∨ n=2 then true else false

/-- Choose one or three as the representative of the indicated pair of increments. -/
def pick (b : Bool) : F := if b then 1 else 3

theorem pair (n : F) (hn : n ≠ 0) :
    side (flip n) = side n ∧ (pick (side n)=n ∨ pick (side n)=flip n) :=
  (show ∀ z : F, z ≠ 0 → side (flip z) = side z ∧
    (pick (side z)=z ∨ pick (side z)=flip z) by decide) n hn

/-- The four possible rows in the exceptional fibre other than its center. -/
abbrev Away := {a : F // a ≠ 1}
/-- A return class records an increment at row one or an increment pair at another row. -/
abbrev Lane := NZ ⊕ (Away × Bool)

/-- Keep the increment at row one and otherwise record its normalized pair. -/
def lane (a : F) (d : NZ) : Lane :=
  if h : a=1 then .inl d else .inr (⟨a,h⟩,side (d.val/(a-1)))

/-- The row at which a return class meets the exceptional fibre. -/
def base : Lane → F
  | .inl _ => 1
  | .inr (a,_) => a.val

/-- Choose a nonzero initial increment from the return class. -/
def start : Lane → NZ
  | .inl d => d
  | .inr (a,b) => ⟨pick b * (a.val-1),
      mul_ne_zero (by cases b <;> decide) (sub_ne_zero.mpr a.property)⟩

theorem sample_lane (g : Lane) : lane (base g) (start g) = g := by
  rcases g with d|⟨a,b⟩
  · simp [lane,base,start]
  · have scale_back : pick b * (a.val-1)/(a.val-1) = pick b :=
      (div_eq_iff (sub_ne_zero.mpr a.property)).mpr rfl
    have ok : side (pick b) = b := by cases b <;> decide
    simp only [lane,base,start,dite_eq_right a.property,scale_back,ok]

theorem lane_rules (a : F) (d : NZ) :
    base (lane a d) = a ∧ lane a (again a d) = lane a d ∧
      (start (lane a d)=d ∨ start (lane a d)=again a d) := by
  by_cases h : a=1
  · subst a
    simp [lane,base,start,central]
  let n := d.val/(a-1)
  have hn := sub_ne_zero.mpr h
  have nonzero : n ≠ 0 := div_ne_zero d.property hn
  have e : d.val = n*(a-1) := (div_mul_cancel₀ _ hn).symm
  have e' := scale a d n e
  have nt : (again a d).val/(a-1) = flip n := (div_eq_iff hn).mpr e'
  obtain ⟨same,choice⟩ := pair n nonzero
  have q : lane a d = .inr (⟨a,h⟩,side n) := by simp [lane,h,n]
  rw [q]
  refine ⟨rfl,?_,?_⟩
  · simp only [lane,dite_eq_right h,nt,same]
  · rcases choice with v|v
    · exact Or.inl (Subtype.ext ((congrArg (fun t : F => t*(a-1)) v).trans e.symm))
    · exact Or.inr (Subtype.ext ((congrArg (fun t : F => t*(a-1)) v).trans e'.symm))

end LegendrePairs.Order25.FifthCensus.GapPair.Reset
end
