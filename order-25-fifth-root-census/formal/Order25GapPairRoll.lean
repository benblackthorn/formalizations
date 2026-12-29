module

public import Order25GapPairTurn
public import Mathlib.Algebra.Field.ZMod

public section

/- Invariant on the actual one-step pull. At a return we compare
   lanes, not incoming and outgoing raw frequencies. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Reset
open LegendrePairs.Order25.Lines (tone_zero)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- A nonzero fibre step and a return class specify one mixed primary cycle. -/
abbrev Extra := NZ × Lane

/-- Recover the return class by following the line back to fibre four. -/
@[expose]
def slot (s k : F) (p d : NZ) : Lane :=
  lane (s - (k-4)/p.val*d.val) d

/-- Label a mixed mode by its fibre step and the return class of its outgoing row increment. -/
@[expose]
def code (s k : F) (p r : NZ) : Extra := (p,slot s k p (jump s k r))

theorem at_start (a : F) (p d : NZ) : slot a 4 p d = lane a d := by
  simp [slot]

theorem roll (s k : F) (p d : NZ) :
    code s k p (launch s k d) =
      code (s+d.val) (k+p.val) p (launch s (k+p.val) d) := by
  let t := s+d.val
  let l := k+p.val
  have forward : (l-4)/p.val = (k-4)/p.val+1 := by
    apply (div_eq_iff p.property).mpr
    rw [add_mul,div_mul_cancel₀ _ p.property,one_mul]
    unfold l
    ring
  have same : s - (k-4)/p.val*d.val = t - (l-4)/p.val*d.val := by
    rw [forward]
    unfold t
    ring
  change (p,slot s k p (jump s k (launch s k d))) =
    (p,slot t l p (jump t l (launch s l d)))
  rw [jump_launch]
  apply Prod.ext
  · rfl
  · change lane (s - (k-4)/p.val*d.val) d = slot t l p (jump t l (launch s l d))
    rw [same]
    by_cases hit : l=4
    · have prev : t-d.val=s := by unfold t; ring
      have step : jump t 4 (launch s 4 d) = again t d := by unfold again; rw [prev]
      rw [hit,at_start,step,sub_self,zero_div,zero_mul,sub_zero]
      exact (lane_rules t d).2.1.symm
    · have step : jump t l (launch s l d) = d := by
        rw [plain_launch s l d hit]
        have e := jump_launch t l d
        rw [plain_launch t l d hit] at e
        exact e
      rw [step]; rfl

theorem code_edge (s k t l : F) (hs : t ≠ s) (hk : l ≠ k) :
    code s k (hop 1 one_ne_zero hk) (hop 1 one_ne_zero (port_ne k hs)) =
    code t l (hop 1 one_ne_zero hk) (hop 1 one_ne_zero (port_ne l hs)) := by
  let d := hop 1 one_ne_zero hs
  let p := hop 1 one_ne_zero hk
  have rt : s+d.val=t := by change s+1*(t-s)=t; ring
  have kl : k+p.val=l := by change k+1*(l-k)=l; ring
  have rawHop (j : F) : launch s j d = hop 1 one_ne_zero (port_ne j hs) := by
    apply Subtype.ext
    change port j (s+d.val)-port j s = 1*(port j t-port j s)
    rw [rt,one_mul]
  have e := roll s k p d
  rw [rt,kl,rawHop k,rawHop l] at e
  exact e

/-- Copy a chosen complex value to every site of the corresponding mixed cycle. -/
@[expose]
def spread (v : Extra → ℂ) : Mixed := fun s k p r => v (code s k p r)

theorem insert_single (f : Pure → ℂ) (v : Extra → ℂ) :
    assemble f (spread v) ∈ oneClock false := by
  apply (one_edges false _).mpr
  apply (assembly_edges false 1 one_ne_zero f _).mpr
  intro s k t l hs hk
  rw [show tilt false=0 by rfl,mul_zero,zero_mul,neg_zero,tone_zero,one_mul]
  exact congrArg v (code_edge s k t l hs hk)

/-- Sample each primary mixed cycle at its representative site in fibre four. -/
@[expose]
def extraRead (x : Modes) : Extra → ℂ := fun i =>
  mixedRead x (base i.2) 4 i.1 (launch (base i.2) 4 (start i.2))

theorem read_extra (f : Pure → ℂ) (v : Extra → ℂ) :
    extraRead (assemble f (spread v)) = v := by
  funext i
  rcases i with ⟨p,g⟩
  change mixedRead (assemble f (spread v)) (base g) 4 p (launch (base g) 4 (start g)) = v (p,g)
  rw [read_mixed]
  change v (p,slot (base g) 4 p (jump (base g) 4 (launch (base g) 4 (start g)))) = _
  rw [jump_launch,at_start,sample_lane]

end LegendrePairs.Order25.FifthCensus.GapPair.Reset
end
