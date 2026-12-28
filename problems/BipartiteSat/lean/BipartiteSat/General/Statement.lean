import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic

/-! A stand-alone statement in terms of sets of edges. Neither the proof
nor its definitions are imported here. Subtraction is in the natural numbers. -/
namespace UnorderedBiclique
open Finset
variable {m n : ℕ}

abbrev Graph (m n : ℕ) := Finset (Fin m × Fin n)

def shapes (s t : ℕ) (S : Finset (Fin m)) (T : Finset (Fin n)) :=
  (S.card = s ∧ T.card = t) ∨ (S.card = t ∧ T.card = s)

def free (s t : ℕ) (E : Graph m n) :=
  ∀ S T, shapes s t S T → ¬ S ×ˢ T ⊆ E

def strong (s t : ℕ) (E : Graph m n) :=
  ∀ e : Fin m × Fin n, e ∉ E →
    ∃ S T, shapes s t S T ∧ S ×ˢ T ⊆ insert e E ∧ ¬ S ×ˢ T ⊆ E

def ordinary (s t : ℕ) (E : Graph m n) :=
  free s t E ∧ ∀ e : Fin m × Fin n, e ∉ E → ¬free s t (insert e E)

def answer (m n s t : ℕ) :=
  let gap := (t-s)-(n-m)
  let k := min (m-(t-1)) (gap/2)
  m*n - (m-(s-1)) * (n-(t-1)) - k*(gap-k)

def exactMinimum (m n : ℕ) (P : Graph m n → Prop) (a : ℕ) : Prop :=
  (∃ E, P E ∧ E.card = a) ∧ ∀ E, P E → a ≤ E.card

def Claim : Prop :=
  ∀ m n s t : ℕ, m ≤ n → 1 ≤ s → s ≤ t →
    exactMinimum m n (ordinary s t) (answer m n s t) ∧
    exactMinimum m n (strong s t) (answer m n s t)

end UnorderedBiclique
