import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

/-- The number of increasing position masks of `y` whose output is `x`. -/
def deletionEmbeddingCount {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) : ℕ :=
  ((List.ofFn y).sublists.filter (fun word => word = List.ofFn x)).length

/-- The posterior Shannon entropy in bits of a uniform input of length `n`
    given the deletion output `x`, as in equations (1)–(3). -/
noncomputable def deletionEntropyBits (n : ℕ) {m : ℕ} (x : Fin m → Bool) : ℝ :=
  (∑ y : Fin n → Bool,
    Real.negMulLog ((deletionEmbeddingCount x y : ℝ) /
      ((Nat.choose n m * 2 ^ (n - m) : ℕ) : ℝ))) / Real.log 2

/-- The length-`m` prefix of 1010…, with `true` representing 1. -/
def alternatingDeletionOutput (m : ℕ) (i : Fin m) : Bool :=
  decide (i.val % 2 = 0)

/-- The eventual maximum question in Section V, with output length fixed before
    the threshold on the input length. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, m ≤ N ∧ ∀ n : ℕ, N < n →
    ∀ x : Fin m → Bool,
      deletionEntropyBits n x ≤ deletionEntropyBits n (alternatingDeletionOutput m)
