import Target

/-!
Pain's Conjecture 2.5 for the frozen recursion.

Rows one, two and three have the closed forms `(n + 2) % N`, `(2 * n + 3) % N`
and `(2 ^ (n + 3) - 3) % N`. Modulo `2 ^ k` with `k ≥ 3`, row three grows
strictly below the threshold `k - 3` and takes the value `2 ^ k - 3` from that
threshold on. A row with these two properties passes both of them to the next
row, so by induction on the depth the threshold `τ = k - 3 ≤ k` works for every
depth `m ≥ 3`. The argument follows the TrureTuring declaration
`D5.S3.Arith.Congruence.PainAckermann.pain_conjecture_2_5` and is restated here
against the frozen target definition.
-/

private theorem pain_row_one (N n : Nat) : painModularAckermann N 1 n = (n + 2) % N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (painModularAckermann N 1 n + 1) % N = (n + 1 + 2) % N
    rw [ih, Nat.mod_add_mod]

private theorem pain_row_two (N n : Nat) : painModularAckermann N 2 n = (2 * n + 3) % N := by
  induction n with
  | zero => exact pain_row_one N 1
  | succ n ih =>
    change painModularAckermann N 1 (painModularAckermann N 2 n) = (2 * (n + 1) + 3) % N
    rw [pain_row_one, ih, Nat.mod_add_mod]
    exact congrArg (· % N) (by omega)

private theorem pain_lt_two_pow (j : Nat) : j < 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

private theorem pain_row_three (N n : Nat) :
    painModularAckermann N 3 n = (2 ^ (n + 3) - 3) % N := by
  induction n with
  | zero => exact pain_row_two N 1
  | succ n ih =>
    change painModularAckermann N 2 (painModularAckermann N 3 n) = (2 ^ (n + 1 + 3) - 3) % N
    rw [pain_row_two, ih]
    have hp : 3 ≤ 2 ^ (n + 3) := by
      have := pain_lt_two_pow (n + 3)
      omega
    have hexp : 2 ^ (n + 1 + 3) = 2 ^ (n + 3) * 2 := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.pow_succ]
    rw [hexp]
    have key : Nat.ModEq N (2 * ((2 ^ (n + 3) - 3) % N) + 3) (2 ^ (n + 3) * 2 - 3) := by
      have h1 : Nat.ModEq N (2 * ((2 ^ (n + 3) - 3) % N) + 3) (2 * (2 ^ (n + 3) - 3) + 3) :=
        Nat.ModEq.add_right 3 (Nat.ModEq.mul_left 2 (Nat.mod_modEq _ N))
      have h2 : 2 * (2 ^ (n + 3) - 3) + 3 = 2 ^ (n + 3) * 2 - 3 := by omega
      rw [h2] at h1
      exact h1
    exact key

private theorem pain_row_three_threshold (k : Nat) (hk : 3 ≤ k) :
    (∀ n < k - 3, n < painModularAckermann (2 ^ k) 3 n) ∧
    (∀ n ≥ k - 3, painModularAckermann (2 ^ k) 3 n = 2 ^ k - 3) := by
  have hN := pain_lt_two_pow k
  constructor
  · intro n hn
    have hpow : 2 ^ (n + 3) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp := pain_lt_two_pow (n + 3)
    rw [pain_row_three, Nat.mod_eq_of_lt (show 2 ^ (n + 3) - 3 < 2 ^ k by omega)]
    omega
  · intro n hn
    have hexp : n + 3 = k + (n + 3 - k) := by omega
    rw [pain_row_three, hexp, Nat.pow_add]
    have hq : 0 < 2 ^ (n + 3 - k) := by positivity
    have hsplit :
        2 ^ k * 2 ^ (n + 3 - k) - 3 =
          (2 ^ k - 3) + 2 ^ k * (2 ^ (n + 3 - k) - 1) := by
      have hmul : 2 ^ k * 2 ^ (n + 3 - k) =
          2 ^ k * (2 ^ (n + 3 - k) - 1) + 2 ^ k := by
        conv_lhs => rw [show 2 ^ (n + 3 - k) = (2 ^ (n + 3 - k) - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem pain_next_row {N m h c : Nat} (hc : h ≤ c)
    (grow : ∀ n < h, n < painModularAckermann N m n)
    (absorb : ∀ n ≥ h, painModularAckermann N m n = c) :
    (∀ n < h, n < painModularAckermann N (m + 1) n) ∧
    (∀ n ≥ h, painModularAckermann N (m + 1) n = c) := by
  have lower (x : Nat) : min (x + 1) c ≤ painModularAckermann N m x := by
    by_cases hx : x < h
    · have := grow x hx
      omega
    · rw [absorb x (by omega)]
      exact Nat.min_le_right _ _
  let orbit (t : Nat) : Nat := Nat.rec 1 (fun _ value => painModularAckermann N m value) t
  have orbit_bound (t : Nat) : min (t + 1) c ≤ orbit t := by
    induction t with
    | zero => exact Nat.min_le_left _ _
    | succ t ih =>
      change min (t + 1 + 1) c ≤ painModularAckermann N m (orbit t)
      have step := lower (orbit t)
      omega
  have row_eq (n : Nat) : painModularAckermann N (m + 1) n = orbit (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change painModularAckermann N m (painModularAckermann N (m + 1) n) =
        painModularAckermann N m (orbit (n + 1))
      rw [ih]
  constructor
  · intro n hn
    have bound := orbit_bound (n + 1)
    rw [row_eq]
    omega
  · intro n hn
    have bound := orbit_bound n
    rw [row_eq]
    exact absorb (orbit n) (by omega)

private theorem pain_row_threshold (k m : Nat) (hk : 3 ≤ k) (hm : 3 ≤ m) :
    (∀ n < k - 3, n < painModularAckermann (2 ^ k) m n) ∧
    (∀ n ≥ k - 3, painModularAckermann (2 ^ k) m n = 2 ^ k - 3) := by
  have hc : k - 3 ≤ 2 ^ k - 3 := by
    have := pain_lt_two_pow k
    omega
  induction m, hm using Nat.le_induction with
  | base => exact pain_row_three_threshold k hk
  | succ m _ ih => exact pain_next_row hc ih.1 ih.2

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk m hm
  exact ⟨k - 3, by omega, (pain_row_threshold k m hk hm).2⟩
