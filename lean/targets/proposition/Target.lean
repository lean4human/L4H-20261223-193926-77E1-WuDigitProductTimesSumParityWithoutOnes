import Mathlib.Data.Nat.Digits.Defs

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ d ∈ Nat.digits 10 n, d ≠ 0 ∧ d ≠ 1) →
    (Nat.digits 10 n).prod * (Nat.digits 10 n).sum ∣ n →
    n % 2 = 0
