module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalDSLLift
public import OAITensorDiagonalHostCargo

import OAITensorDiagonalBound
import OAITensorDiagonalDSLLogic
import OAITensorDiagonalHostCodec

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)
/-- An array of `arity s` box and amount pairs for a packet's charge contributions. -/
abbrev Notes := Fin (arity s) → Box s × Amt s
/-- Encodes a packet's notes by encoding the box and amount at each note index. -/
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

/-- Stores a packet's label, weight, three special amounts and charge notes. -/
structure Payload where
  /-- The label included in the payload data supplied to permission tests. -/
  label : Label s
  /-- The packet's weight in `{-1, 0, 1}`, used in the plan's weight product. -/
  wt : Weight
  /-- The payload's three signed contributions to the special totals. -/
  special : Fin 3 → Amt s
  /-- The box and amount pairs used to compute the packet's charge at each box. -/
  notes : Notes s

/-- Identifies a payload with the tuple of its label, weight, special amounts and notes. -/
def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encodes a payload as the product of the codecs for its four fields. -/
abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s

/-- Encodes the optional header and payload supplied to a permission test. -/
abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

/-- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/-- Permission-test script. -/
abbrev Script := JointPairs.Script (testBudget s) s.gateWidth
/-- Encodes a permission script as `testBudget s` words of width `s.gateWidth`. -/
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

/-- Combines a payload with a script for requesting input bits. -/
structure Packet where
  /-- The packet's payload, used in requests and in the signed count. -/
  body : Payload s
  /-- The script used with the payload and an optional header to form requests. -/
  script : Script s

/-- Identifies a packet with the pair of its payload and script. -/
def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Encodes a packet by combining the payload and script codecs. -/
abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom
instance : LinearOrder (Packet s) := (packetCodec s).order

theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (
    Bound.le s
      (.add
        (.add (.block (10^610))
          (.add
            (.add (.add (.lit 0) (.lit 37))
              (.add
                (.add (.mul (.lit 3) (.add (.block (10^612)) (.lit 1)))
                  (.mul (.block (10^600))
                    (.add (.add (.add (.block (10^611)) (.block (10^612))) (.lit 1)) (.lit 1))))
                (.lit 1))) (.lit 1))) (.lit 1)) (.block (10^615)) rfl)

theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w s.gateWidth)
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (
    Bound.le s
      (.add (.add (.block (10^615)) (.mul (.block (10^700)) (.add (.block 30000) (.lit 1))))
        (.lit 1)) (.block (10^710)) rfl)

theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (
    Bound.le s
      (.add (.add (.add (.mul (.lit 3) (.block (10^9))) (.lit 1)) (.block (10^615))) (.lit 1))
      (.block (10^620)) rfl)

/-- The number of request slots per packet in the joint-pair test at scale `s`. -/
@[expose]
def requests := JointPairs.count (dataCodec s) (testBudget s)

theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  exact Bound.le s
    (.pow (.add (.ofLe ((fast_data s 0).len_le) (.block (10^620))) (.block (10^700))) 2)
    (.block (10^710)) rfl

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) s.gateWidth ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact Bound.le s (.ofLe (requests_le s) (.logBlock (10^710))) (.exp (.block 1)) rfl
  exact Bound.le s (.add (.ofLe h (.block 1)) (.add (.block 30000) (.block 30000))) (.block 1000000)
    rfl

/-- Log ordinary packets per site. -/
@[expose]
def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Fin (2 ^ (qh s)))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, pow_qh]

/-- Assigns one packet to each ordinary seat and to the exterior seat at a site. -/
abbrev Plan := Seat s → Packet s

/-- Assigns a plan to each site at scale `s`. -/
abbrev Plans := s.pid → Plan s

/-- Encodes a site's plan by applying the packet codec at each seat. -/
abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact Bound.le s
      (.mul (.add (.block (peak - gap / 10)) (.lit 1)) (.add (.block (10^710)) (.lit 1)))
      (.block (peak - 2 * gap / 30)) rfl)

variable {s}

/-- Uses the optional header and packet to find the input-bit index for a request slot. -/
@[expose]
def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i

/-- Holds when every input bit requested by the packet with the optional header is true. -/
@[expose]
def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true

/-- Sums the `postAt` contributions of the notes at the given box. -/
@[expose]
def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

/-- Forms a site's header from its index, its input bit and the supplied pin. -/
@[expose]
def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

/-- Returns the header at the exterior seat and `none` at every ordinary seat. -/
@[expose]
def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The ordinary packets. -/
@[expose]
def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)

/-- Flattens the ordinary packet blocks from all sites into one queue. -/
@[expose]
def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

/-- Multiplies the weights of all packets in one plan, including the exterior packet. -/
@[expose]
def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

/-- Multiplies the plan weights over all sites. -/
@[expose]
def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

/-- Holds when all packets are allowed for the input and
pin, with headers only at exterior seats. -/
@[expose]
def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

/-- Requires permission, a sorted ordinary queue, bounded
box totals and nonpositive special totals. -/
structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

/-- Our universal signed count. -/
@[expose]
def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

/-! ## Casting admissibility (except sorting) as cargo -/

/-- The signed amount whose value is zero. -/
@[expose]
def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
/-- The signed amount of one used for each request charge. -/
@[expose]
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
/-- The amount `-(2 ^ span s)` credited to a site whose input bit is true. -/
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

/-- Indexes a packet's posts by note, special component or request slot. -/
abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

/-- Notes, specials, requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

/-- Indexes a site's credit entry and the posts for each of its packet seats. -/
abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

/-- Returns the site's credit letter at `none` or the letter for an indexed packet post. -/
def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

/-- Embeds a site's post indices, including its credit entry, into its cargo block positions. -/
def allot (s : Scale) : AllPosts s ↪ Fin (2 ^ (ch s)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Fintype.card_fin, pow_ch]
    exact Bound.le s
      (.add
        (.mul (.add (.block (peak - gap / 10)) (.lit 1))
          (.add (.block (10^600)) (.add (.lit 3) (.ofLe (requests_le s) (.block (10^710))))))
        (.lit 1)) (.block (peak - gap / 20)) rfl))

/-- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)

/-- Packs a site's letters from its header and plan into
a cargo block, padding with zero amounts. -/
@[expose]
def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

/-- Sums all cargo letters' charges at the given address over all sites and block positions. -/
def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]

/-- The type of request indices given by a site, a seat and a request slot. -/
abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

/-- Returns the input-bit index requested at the given site, seat and request slot. -/
def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

/-- The finite set of request indices that target the given input-bit index. -/
def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    exact if_congr Iff.rfl rfl rfl

theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact Bound.le s
    (.logMul .logProcessors
      (.logMul (.logAdd (.logBlock (peak - gap / 10)) (.logLit 1 0))
        (.ofLe (requests_le s) (.logBlock (10^710))))) (.exp (.block (10^610))) rfl

theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, ite_eq_right hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega

theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _

end

/-! ## Complexity -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl

theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff

theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩

variable {h : σ → s.Header} {u : σ → Plan s}

theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)

theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact Bound.le s (.mul (.add (.block (peak - gap / 10)) (.lit 1)) (.mul (.lit 2) (.lit 6)))
        (.block (10^1020)) rfl)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
