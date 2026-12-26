import Target
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

private theorem one_prime_is_three {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpo : p % 2 = 1) (hpq : p ≤ q) (hqr : q ≤ r)
    (hm : (p*q + p*r + q*r) % 3 = 1) : p = 3 := by
  by_contra hn
  have notZero (a : ℕ) (ha : Nat.Prime a) (hne : a ≠ 3) : a % 3 ≠ 0 := by
    intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime ha).1 hd with v | v
    · omega
    · exact hne v.symm
  have ph := notZero p hp hn
  have p5 : 5 ≤ p := by have := hp.two_le; omega
  have hq3 : q ≠ 3 := by omega
  have hr3 : r ≠ 3 := by omega
  have qh := notZero q hq hq3
  have rh := notZero r hr hr3
  have pa : p % 3 = 1 ∨ p % 3 = 2 := by have := Nat.mod_lt p (by decide : 0 < 3); omega
  have qa : q % 3 = 1 ∨ q % 3 = 2 := by have := Nat.mod_lt q (by decide : 0 < 3); omega
  have ra : r % 3 = 1 ∨ r % 3 = 2 := by have := Nat.mod_lt r (by decide : 0 < 3); omega
  have hm' : ((p%3)*(q%3) + (p%3)*(r%3) + (q%3)*(r%3)) % 3 = 1 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hm
  rcases pa with p1|p2 <;> rcases qa with q1|q2 <;> rcases ra with r1|r2 <;>
    simp_all

theorem missed_of_prime_mod_three {P : ℕ} (primeP : P.Prime) (hP : 3 < P) (cong : P % 3 = 1) :
    missedPrimeSum (4 * P - 9) := by
  refine ⟨by omega, ?_⟩
  rintro ⟨p, q, r, hp, hq, hr, hpo, hqo, hro, hpq, hqr, eq⟩
  have hmod : (p*q + p*r + q*r) % 3 = 1 := by rw [eq]; omega
  have hp3 := one_prime_is_three hp hq hr hpo hpq hqr hmod
  subst p
  have hq5 : 5 ≤ q := by
    by_contra! h
    have h3 : q = 3 := by omega
    subst q
    have hz : (3*3 + 3*r + 3*r) % 3 = 0 := by omega
    omega
  have hr5 : 5 ≤ r := hq5.trans hqr
  let a := (q + 3) / 2
  let b := (r + 3) / 2
  have ha : 2*a = q+3 := by dsimp [a]; omega
  have hb : 2*b = r+3 := by dsimp [b]; omega
  have hfact : a*b = P := by
    have w : 4 * (a*b) = 4*P := calc
      4 * (a*b) = (2*a)*(2*b) := by ring
      _ = (q+3)*(r+3) := by rw [ha, hb]
      _ = (3*q+3*r+q*r)+9 := by ring
      _ = 4*P := by omega
    omega
  rcases (Nat.dvd_prime primeP).mp (show a ∣ P from ⟨b, hfact.symm⟩) with a1 | aP
  · omega
  · have h := hfact
    rw [aP] at h
    have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left primeP.pos (by simpa using h)
    omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨B, bound⟩
  obtain ⟨P, hp, hgt, hcong⟩ := Nat.exists_prime_gt_modEq_one (k := 3) (B + 4) (by decide)
  have hmiss := missed_of_prime_mod_three hp (by omega) hcong
  have := bound (4 * P - 9) hmiss
  omega
