module

public import NormCertificate
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime

public section

namespace TernaryMate

abbrev CertifiedPrime := {p : ℕ // p.Prime}

/-- Certify a prime using the complete factorization of its predecessor and a generator. -/
@[expose] def primeFromLucas (p g : ℕ) (f : List (CertifiedPrime × ℕ))
    (ok : Mathlib.Tactic.Primality.lucasCheck p g (f.map fun t => (t.1.val,t.2)) = true) :
    CertifiedPrime :=
  ⟨p, Mathlib.Tactic.Primality.prime_of_lucasCheck (by
    intro t h
    obtain ⟨⟨q,e⟩,_,rfl⟩ := List.mem_map.mp h
    exact q.property) ok⟩

structure InertWitness where
  prime : CertifiedPrime
  point : Certificate

@[expose] def InertWitness.check (v : InertWitness) : Bool :=
  let p := v.prime.val
  haveI : NeZero (p*p) := ⟨Nat.mul_ne_zero v.prime.property.ne_zero v.prime.property.ne_zero⟩
  p%3 == 2 && v.point.check 47 p

theorem InertWitness.sound (v : InertWitness) (h : v.check=true) :
    ¬ ∃ b, ∀ s : ZMod 47, s≠0 →
      complexLag (word v.point.digits) s + complexLag b s = -2 := by
  let p := v.prime.val
  have : Fact p.Prime := ⟨v.prime.property⟩
  have : NeZero (p*p) := ⟨Nat.mul_ne_zero v.prime.property.ne_zero v.prime.property.ne_zero⟩
  have h' : (p%3 == 2 && v.point.check 47 p)=true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨hp,hc⟩ := h'
  exact Certificate.sound (p:=p) hp hc
end TernaryMate
