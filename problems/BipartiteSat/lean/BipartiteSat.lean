import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! Balanced bipartite graphs. Each ordered pair is one left-to-right edge.
The research questions below are propositions, with no assertion of their truth. -/

namespace BipartiteSat
open Finset
open scoped Classical

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
variable {n : ℕ}

def Rows (R : Fin n → Fin n → Prop) (t : ℕ) : Prop :=
  ∃ x y, x ≠ y ∧ ∃ S : Finset (Fin n), t ≤ S.card ∧ ∀ j ∈ S, R x j ∧ R y j

def Contains (E : Edges n) (t : ℕ) : Prop :=
  Rows (fun x j => (x,j) ∈ E) t ∨ Rows (fun j x => (x,j) ∈ E) t

def Saturated (E : Edges n) (t : ℕ) : Prop :=
  ¬ Contains E t ∧ ∀ e : Fin n × Fin n, e ∉ E → Contains (insert e E) t

def ExactAt (n t m : ℕ) : Prop :=
  (∃ E : Edges n, Saturated E t ∧ E.card = m) ∧
  ∀ E : Edges n, Saturated E t → m ≤ E.card

def Target (t : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ExactAt n t (t*n - t^2/4)

def FirstTarget : Prop := Target 5
def FamilyTarget : Prop := ∀ t : ℕ, 3 ≤ t → Target t

noncomputable def common (R : Fin n → Fin n → Prop) (x y : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => R x j ∧ R y j)

theorem rows_iff (R : Fin n → Fin n → Prop) (t : ℕ) :
    Rows R t ↔ ∃ x y, x ≠ y ∧ t ≤ (common R x y).card := by
  constructor
  · rintro ⟨x,y,hxy,S,hs,h⟩
    refine ⟨x,y,hxy,hs.trans (card_le_card ?_)⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_univ j, h j hj⟩
  · rintro ⟨x,y,hxy,h⟩
    exact ⟨x,y,hxy,common R x y,h,fun _ hj => (mem_filter.mp hj).2⟩

-- These two statements check the arithmetic only. Deriving the edge count
-- from graph hypotheses is a separate obligation.
theorem surplus_identity (n δ v : ℤ) :
    δ + v + 4*(n-δ) + δ*(n-1-v) =
      5*n - 3*δ - 1 + (δ-1)*(n-1-v) := by ring

theorem two_forces_equality {n v m : ℤ} (hv : v ≤ n-1)
    (count : 2 + v + 4*(n-2) + 2*(n-1-v) ≤ m) (small : m ≤ 5*n-7) :
    v = n-1 ∧ m = 5*n-7 := by omega

#print axioms rows_iff
#print axioms surplus_identity
#print axioms two_forces_equality
end BipartiteSat
