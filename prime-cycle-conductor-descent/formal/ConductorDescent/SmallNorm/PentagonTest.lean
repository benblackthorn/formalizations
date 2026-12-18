module

public import ConductorDescent.SmallNorm.SiteRatios

/-!
# A single pentagon beside a three-set

The rectangular identity fails whether the pentagon belongs
to the base translate or not. Outside that translate only the
forward orientation contributes at the two chosen sites.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k m s : ℕ} {D : Multiset ℂ} {b c w v : ℂ}
  {G : Type u} [CommGroup G] [Fintype G] {B : G → ℂ}

/-- Ratios in one fifth-root direction do not change in a seventh-root direction. -/
@[expose]
def RectangleLaw (f : ℂ → G) : Prop :=
  ∀ v ∈ roots 5, ∀ d ∈ roots 7, ∀ e ∈ roots 7, ∀ w : ℂ, w ≠ 0 →
    difference v f (d / w) = difference v f (e / w)

/-- It suffices to compare two allowed letters of the pentagon. -/
@[expose]
def PentagonLaw (m : ℕ) (b c : ℂ) (f : ℂ → G) : Prop :=
  ∀ w ∈ cycleBag 5 b, Avoids m c w → ∀ v ∈ cycleBag 5 b, Avoids m c v →
    ∀ d ∈ roots 7, ∀ e ∈ roots 7,
      difference (w / v) f (d / w) = difference (w / v) f (e / w)

theorem pentagon_quotient (hw : w ∈ cycleBag 5 b) (hv : v ∈ cycleBag 5 b)
    (nb : b ≠ 0) : w / v ∈ roots 5 := by
  change (w / v) ^ 5 = 1
  rw [div_pow, cycle_power (by decide) hw, cycle_power (by decide) hv,
    div_self (pow_ne_zero _ nb)]

theorem pentagon_nonzero (nb : b ≠ 0) (hw : w ∈ cycleBag 5 b) : w ≠ 0 :=
  fun zero => pow_ne_zero 5 nb ((cycle_power (by decide) hw).symm.trans
    (by rw [zero, zero_pow (by decide)]))

theorem base_pentagon (hk : 0 < k) (odd : Odd (Fintype.card G)) (hb : b ∈ roots k)
    (cop : Nat.Coprime 5 m) (sd : 7 ∣ m) (sp : s.Prime) (dv : s ∣ m)
    (legal : AllLetters 7 D) (nd : D.Nodup) (three : D.card = 3)
    (eq : rowBag B = D + (cycleBag 5 b + cycleBag s c))
    (fixed : PentagonLaw m b c (moment B D)) (root : b ^ 35 = 1) : False := by
  obtain ⟨w, hw, _, _, _, left, _⟩ := pentagon_sites hk hb cop c
  obtain ⟨v, hv, diff, right, pair⟩ := seventh_partner hk hb root sd hw left
  have letters : AllLetters m D := fun x h => letter_of_dvd sd (legal x h)
  obtain ⟨i, hi⟩ := isolated_site hk hb cop letters sp dv eq hw left
  obtain ⟨j, hj⟩ := isolated_site hk hb cop letters sp dv eq hv right
  have ne : i ≠ j := fun e => diff (hi.1.symm.trans (e.symm ▸ hj.1))
  apply exclude_paired_sites odd ne legal nd three pair
  intro d hd e he
  rw [← paired_sites sd letters hi hj pair hd, ← paired_sites sd letters hi hj pair he]
  exact fixed _ hw left _ hv right _ hd _ he

private theorem pentagon_power (hw : w ∈ cycleBag 5 b) : w ^ 35 = b ^ 35 := by
  change w ^ (5 * 7) = b ^ (5 * 7)
  rw [pow_mul, pow_mul, cycle_power (by decide) hw]

private theorem forward (sd : 7 ∣ m) (sp : s.Prime) (dv : s ∣ m)
    (legal : AllLetters 7 D) (eq : rowBag B = D + (cycleBag 5 b + cycleBag s c))
    (out : (b ^ 35)⁻¹ ≠ b ^ 35) {i : G} (hw : w ∈ cycleBag 5 b)
    (away : Avoids m c w) (nw : w ≠ 0) (site : Isolated m B w i)
    {d : ℂ} (hd : d ∈ roots 7) : moment B D (d / w) = i ^ D.count d := by
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  have letters : AllLetters m D := fun x h => letter_of_dvd sd (legal x h)
  rw [moment, site.targets_at letters (letter_of_dvd sd hd) nd nw, div_eq_self]
  apply prod_eq_one
  intro j _
  have miss : (d / w)⁻¹ * B j ∉ D := by
    intro hit
    have get {r : ℕ} (rd : 7 ∣ r) : B j ^ r = (w ^ r)⁻¹ := by
      have l : AllLetters r D := fun x h => letter_of_dvd rd (legal x h)
      have h := target_label l (inv_ne_zero (div_ne_zero nd nw)) _ hit
      rwa [inv_pow, inv_inv, div_pow, show d ^ r = 1 from letter_of_dvd rd hd, one_div] at h
    have mem := separate_label letters sp dv eq j
      ((get sd).symm ▸ inv_ne_one.mpr away.1) ((get sd).symm ▸ away.2.2)
    exact out (by rw [← pentagon_power hw, ← get (by decide : 7 ∣ 35),
      pentagon_power mem, pentagon_power hw])
  rw [Multiset.count_eq_zero.mpr miss, pow_zero]

theorem other_pentagon (ho : Odd k) (odd : Odd (Fintype.card G)) (hb : b ∈ roots k)
    (cop : Nat.Coprime 5 m) (sd : 7 ∣ m) (sp : s.Prime) (dv : s ∣ m)
    (legal : AllLetters 7 D) (nd : D.Nodup) (three : D.card = 3)
    (eq : rowBag B = D + (cycleBag 5 b + cycleBag s c))
    (fixed : PentagonLaw m b c (moment B D)) (root : b ^ 35 ≠ 1) : False := by
  obtain ⟨w, hw, v, hv, diff, left, right⟩ := pentagon_sites ho.pos hb cop c
  have letters : AllLetters m D := fun x h => letter_of_dvd sd (legal x h)
  obtain ⟨i, hi⟩ := isolated_site ho.pos hb cop letters sp dv eq hw left
  obtain ⟨j, hj⟩ := isolated_site ho.pos hb cop letters sp dv eq hv right
  have ne : i ≠ j := fun e => diff (hi.1.symm.trans (e.symm ▸ hj.1))
  have nb := letter_ne_zero ho.pos.ne' hb
  have nz (x : ℂ) (hx : x ∈ cycleBag 5 b) := pentagon_nonzero nb hx
  have out : (b ^ 35)⁻¹ ≠ b ^ 35 := by
    intro h
    have sq : (b ^ 35) ^ 2 = 1 := by
      rw [pow_two]
      exact (congrArg (· * (b ^ 35)) h.symm).trans (inv_mul_cancel₀ (pow_ne_zero _ nb))
    exact root (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (Nat.coprime_two_left.mpr ho) (orderOf_dvd_of_pow_eq_one sq)
      (orderOf_dvd_of_pow_eq_one (show (b ^ 35) ^ k = 1 from letter_pow hb))))
  have read (d) (hd : d ∈ roots 7) :
      difference (w / v) (moment B D) (d / w) = (i / j) ^ D.count d := by
    rw [difference_apply, div_mul_div_cancel₀ (nz w hw),
      forward sd sp dv legal eq out hw left (nz _ hw) hi hd,
      forward sd sp dv legal eq out hv right (nz _ hv) hj hd, div_pow]
  obtain ⟨⟨d, hd, hit⟩, e, he, miss⟩ := seventh_choices legal nd three
  have same := fixed _ hw left _ hv right _ hd _ he
  rw [read d hd, read e he, hit, miss] at same
  exact (by decide : 1 ≠ (0 : ℕ)) (different_exponents odd ne (by decide) (by decide) same)

end ConductorDescent.SmallNorm
