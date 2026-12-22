import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Finite

def wishpool_target_prop : Prop :=
  ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    (∀ k : ℕ,
      Nat.card {f : Fin n → Fin k // ∀ v w, G.Adj v w → f v ≠ f w} =
      Nat.card {f : Fin m → Fin k // ∀ v w, H.Adj v w → f v ≠ f w}) ∧
    ∃ (k : ℕ) (d : Fin k → ℕ),
      Nat.card {f : Fin n → Fin k //
        (∀ v w, G.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : Fin n // f v = i} = d i} ≠
      Nat.card {f : Fin m → Fin k //
        (∀ v w, H.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : Fin m // f v = i} = d i}
