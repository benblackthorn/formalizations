module

public import NormCertificate
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

public section

namespace TernaryMate

/-- A natural number paired with a proof of primality. -/
abbrev CertifiedPrime := {p : ℕ // p.Prime}

/-- Certify a prime using the complete factorization of its predecessor and a generator. -/
@[expose] def primeFromLucas (p g : ℕ) (f : List (CertifiedPrime × ℕ))
    (ok : Mathlib.Tactic.Primality.lucasCheck p g (f.map fun t => (t.1.val,t.2)) = true) :
    CertifiedPrime :=
  ⟨p, Mathlib.Tactic.Primality.prime_of_lucasCheck (by
    intro t h
    obtain ⟨⟨q,e⟩,_,rfl⟩ := List.mem_map.mp h
    exact q.property) ok⟩

/-- A prime and a character certificate for a word of length 47. -/
structure InertWitness where
  /-- The certified prime of the character test. -/
  prime : CertifiedPrime
  /-- The encoded word and character coordinates. -/
  point : Certificate

/-- Check the inert-prime condition and the finite character equations. -/
@[expose] def InertWitness.check (v : InertWitness) : Bool :=
  let p := v.prime.val
  p%3 == 2 && v.point.check 47 p

theorem InertWitness.sound (v : InertWitness) (h : v.check=true) :
    ¬ ∃ b, ∀ s : ZMod 47, s≠0 →
      Census.lag (Census.digits v.point.digits) s + Census.lag b s = -2 := by
  let p := v.prime.val
  have : Fact p.Prime := ⟨v.prime.property⟩
  have : NeZero (p*p) := ⟨Nat.mul_ne_zero v.prime.property.ne_zero v.prime.property.ne_zero⟩
  have h' : (p%3 == 2 && v.point.check 47 p)=true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨hp,hc⟩ := h'
  exact Certificate.sound (p:=p) hp hc
end TernaryMate
