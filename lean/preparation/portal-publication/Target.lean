import Mathlib

/-- The least nonnegative residue recursion in Pain's Definition 2.1. -/
def painModularAckermann (modulus : Nat) : Nat → Nat → Nat
  | 0 => fun n => (n + 1) % modulus
  | depth + 1 => fun n =>
      Nat.rec (painModularAckermann modulus depth 1)
        (fun _ value => painModularAckermann modulus depth value) n

/-- Pain's Conjecture 2.5 on universal threshold absorption. -/
def wishpool_target_prop : Prop :=
  ∀ (k : Nat), 3 ≤ k →
    ∀ m ≥ 3, ∃ τ ≤ k, ∀ n ≥ τ,
      painModularAckermann (2 ^ k) m n = 2 ^ k - 3
