module

public import CensusStatements
public import ScalarTimeNorm
public import NormCertificate

public section

namespace Census
namespace EvenWords
open TimeNorm

/-- The six units in the Eisenstein integers, in cyclic order. -/
@[expose] def unitSix (j : ℕ) : IntegralEisenstein :=
  match j % 6 with
  | 0 => 1
  | 1 => ⟨1,1⟩
  | 2 => ⟨0,1⟩
  | 3 => -1
  | 4 => ⟨-1,-1⟩
  | _ => ⟨0,-1⟩

/-- Round a phase at frequency k to a sixth root. -/
@[expose] def phaseProbe (n k : ℕ) (i : ZMod n) : IntegralEisenstein :=
  unitSix ((12*k*i.val+n)/(2*n))

/-- Test whether a phase probe certifies power above the native bound. -/
@[expose] def overBound (n : ℕ) [NeZero n] (code k : ℕ) : Bool :=
  let v := phaseProbe n k
  decide ((∑ j, v j) = 0 ∧
    2*((n:ℤ)+1)*energy v < energy (conv (lettersOf (digits code)) v))

/-- Each entry gives the ternary word and the frequency of its six-unit probe. -/
@[expose] def probes : List (ℕ × ℕ) := [
  (290826137928327977925963, 11), (597641522698261523435193, 5),
  (34992534358706198587677, 3), (345141139687249991293155, 5),
  (580977783424015552337223, 17), (44815371550716872403363, 25),
  (470486248355578493378397, 29), (304443205623822544767129, 1),
  (105442507070788147763583, 5), (296914632285447175318419, 43),
  (261566425548288722250021, 37), (517426152173292494121105, 19),
  (77851949299450513860495, 7), (713333562013309585550277, 7),
  (49589889472444365423327, 5), (343627024351813594757859, 5),
  (494424315662083086287181, 5), (524609099059846535070519, 23),
  (583118847743893239516591, 17), (652994456092198992595023, 23),
  (283570393996372293131991, 3), (282169311562688255331405, 29),
  (545542288155207251715057, 15), (370251614825239003017603, 19),
  (175745390911137069436167, 3), (43310908842356087421441, 23),
  (570600195948422560177755, 7), (583012505416601725797885, 5),
  (25297959542092376708877, 7), (295790879294142469079343, 37),
  (544717296650752733958913, 5), (263269735200615289935151, 1),
  (32975712914066834128795, 1), (443031284250436023492193, 5),
  (129804776848276949104183, 11), (338369243184688979813185, 19),
  (107325273840350536228747, 5), (547890996752328161660665, 27),
  (459609460217936450080627, 11), (179074259350001132002843, 3),
  (157224745979943198781567, 3), (450174935200021598018443, 11),
  (207906992923935519433147, 9), (457977422483193558898111, 5),
  (160433341851299782595071, 5), (65938476344921798025517, 3),
  (468385786382238327386491, 9), (278844460597424979429343, 41),
  (7866874164900682874419, 5), (583327184123329364383315, 33),
  (305311958375221133664073, 9), (69632622314403295370209, 23),
  (291182296233829591317287, 25), (617619929561730272495531, 15),
  (396524620644892604592347, 9), (592643196261480875018879, 3),
  (244507321797128033644865, 13), (312701444011872817583933, 15),
  (532319247644706815394017, 11), (149600501205607398161333, 3),
  (396066663972206565229811, 1), (439287181707402037373537, 23),
  (21084352798275577601255, 9), (38356221699225220673207, 3),
  (136426247925725305143137, 31), (460104902899291063185665, 13),
  (339128021463921775475663, 31), (184581570207018027388487, 5),
  (347470492535564124523757, 31), (290675094003317732046305, 13),
  (298784010136325724832055, 23), (133446298286081909514551, 29),
  (496375081031319302785613, 19), (96535249064544242561873, 5),
  (149475783531889840686575, 17), (263275878323478451146119, 11),
  (154111544167049346894803, 17), (331160710447900195426655, 15)
]

private def fails (q : ℕ × ℕ) : Bool := overBound 50 q.1 q.2

private theorem first : (probes.take 20).all fails = true := by decide +kernel
private theorem second : ((probes.drop 20).take 20).all fails = true := by decide +kernel
private theorem third : ((probes.drop 40).take 20).all fails = true := by decide +kernel
private theorem fourth : (probes.drop 60).all fails = true := by decide +kernel

private theorem all_probes : probes.all fails = true := by
  have parts : probes = probes.take 20 ++ (probes.drop 20).take 20 ++
      (probes.drop 40).take 20 ++ probes.drop 60 := by decide +kernel
  rw [parts]
  simp only [List.all_append, first, second, third, fourth, Bool.and_self]

theorem no_probe_mate (w k : ℕ) (hk : (w,k) ∈ probes) :
    ¬ ∃ b : Word 50, Pair (digits w) b := by
  have good := of_decide_eq_true (List.all_eq_true.mp all_probes (w,k) hk)
  rintro ⟨b, hb⟩
  exact (not_lt_of_ge (probeBound (digits w) b _ good.1 hb)) good.2

private def exceptional : TernaryMate.Certificate := ⟨520713069484361869810047,24,0⟩

theorem exceptional_no_mate : ¬ ∃ b : Word 50, Pair (digits 520713069484361869810047) b := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact TernaryMate.Certificate.sound (n := 50) (p := 5) (c := exceptional)
    (by decide) (by decide +kernel)

/-- Eighth-root witnesses above the prime 23 for the eight real-sector words. -/
@[expose] def eight : List TernaryMate.Certificate := [
  ⟨7442441389870866389130383, 472, 42⟩,
  ⟨65674038337016391536291183, 57, 487⟩,
  ⟨380163062442104343178462247, 57, 487⟩,
  ⟨358387483997342150050597367, 472, 42⟩,
  ⟨224521685511730723303144907, 57, 487⟩,
  ⟨244861900135126725846722243, 472, 42⟩,
  ⟨181152001583027185433056187, 472, 42⟩,
  ⟨191816122364604119013213443, 57, 487⟩
]

private theorem certs : eight.all (TernaryMate.Certificate.check 56 23) = true := by decide +kernel

theorem eighth_no_mate (c : TernaryMate.Certificate) (hc : c ∈ eight) :
    ¬ ∃ b : Word 56, Pair (digits c.digits) b := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact TernaryMate.Certificate.sound (by decide : 23%3=2) (List.all_eq_true.mp certs c hc)

private def words50 := (residuePairs.flatMap (fun q => [q.1,q.2])).eraseDups
private def words56 := (realResidues.flatMap (fun q => [q.1,q.2])).eraseDups

private theorem roster50 : words50.all (fun w =>
    decide (w = 520713069484361869810047 ∨ w ∈ probes.map Prod.fst)) = true := by decide +kernel

private theorem roster56 : words56.all (fun w => decide (w ∈ eight.map (·.digits))) = true := by
  decide +kernel

end EvenWords

theorem evenSingleExclusions : EvenSingleExclusions := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · intro w hw
    rcases of_decide_eq_true (List.all_eq_true.mp EvenWords.roster50 w hw) with rfl | h
    · exact EvenWords.exceptional_no_mate
    · obtain ⟨⟨x,k⟩,hk,hx⟩ := List.mem_map.mp h
      change x = w at hx
      subst w
      exact EvenWords.no_probe_mate x k hk
  · intro w hw
    have mem := of_decide_eq_true (List.all_eq_true.mp EvenWords.roster56 w hw)
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp mem
    exact EvenWords.eighth_no_mate c h

end Census
