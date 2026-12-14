import Mathlib

def wishpool_target_prop : Prop := (
∀ n : ℕ, 3 ≤ n →
  (Nat.ModEq (n ^ 2) (Nat.choose (2 * n - 1) (n - 1)) 1 ↔
    (Nat.Prime n ∨ ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 2 ∧
      Nat.ModEq (p ^ 4) (Nat.choose (2 * p - 1) (p - 1)) 1))
)
