import Mathlib.Data.Nat.Prime.Defs

def primeProductSum (k : ℕ) : Prop :=
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
    p % 2 = 1 ∧ q % 2 = 1 ∧ r % 2 = 1 ∧ p ≤ q ∧ q ≤ r ∧
    p * q + p * r + q * r = k

def missedPrimeSum (k : ℕ) : Prop :=
  k % 4 = 3 ∧ ¬ primeProductSum k

def wishpool_target_prop : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, missedPrimeSum k → k ≤ B
