import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Local interpolation identities. The parameters p and r stand for s-1 and t-1. -/
namespace BipartiteSat.General
open Finset Polynomial Module
open scoped Classical
noncomputable section
abbrev Table (m n : ℕ) := Fin m → Fin n → Prop
abbrev Vec (m : ℕ) := Fin m → ℚ
abbrev Form (m : ℕ) := Vec m →ₗ[ℚ] ℚ
abbrev tr {m n : ℕ} (g : Table m n) : Table n m := fun j i => g i j
variable {m n p r : ℕ} {g : Table m n}

def Face (g : Table m n) (p r : ℕ) (x : Fin m) (y : Fin n) :=
  ∃ S : Finset (Fin m), S.card=p ∧ x ∉ S ∧ (∀ i ∈ S, g i y) ∧
    ∃ T : Finset (Fin n), T.card=r ∧ ∀ j ∈ T, g x j ∧ ∀ i ∈ S, g i j

def Strong (g : Table m n) (p r : ℕ) :=
  ∀ x y, ¬g x y → Face g p r x y ∨ Face (tr g) p r y x

theorem Strong.flip (h : Strong g p r) : Strong (tr g) p r :=
  fun j i hn => (h i j hn).symm

def node (i : Fin m) : ℚ := i.val

theorem different (S : Finset (Fin m)) : Set.InjOn node (S : Set (Fin m)) := by
  intro i _ j _ he
  exact Fin.ext (by exact_mod_cast (show (i.val:ℚ) = j.val from he))

def evalVec (m : ℕ) (P : ℚ[X]) : Vec m := fun i => P.eval (node i)

def errorAt (S : Finset (Fin m)) (x : Fin m) : Form m :=
  (LinearMap.proj x) - (Polynomial.leval (R := ℚ) (node x)).comp (Lagrange.interpolate S node)

theorem error_apply (S : Finset (Fin m)) (x : Fin m) (f : Vec m) :
    errorAt S x f = f x - (Lagrange.interpolate S node f).eval (node x) := rfl

theorem error_zero {f : Vec m} {S : Finset (Fin m)} (x : Fin m) (hz : ∀ i ∈ S, f i=0) :
    errorAt S x f = f x := by
  have e : Lagrange.interpolate S node f = 0 := by
    rw [Lagrange.interpolate_eq_of_values_eq_on f (0 : Vec m) hz,map_zero]
  rw [error_apply,e,eval_zero,sub_zero]

theorem error_poly {P : ℚ[X]} {S : Finset (Fin m)} (x : Fin m) (hd : P.degree < S.card) :
    errorAt S x (evalVec m P) = 0 := by
  have he : P = Lagrange.interpolate S node (evalVec m P) :=
    Lagrange.eq_interpolate (different S) hd
  rw [error_apply,← he]
  exact sub_self _

/-- A permitted linear identity annihilates low-degree evaluations and has
at least r columns where all involved positions are present edges. -/
def FreeOn (g : Table m n) (r : ℕ) (q : Form m) (T : Finset (Fin n)) :=
  T.card = r ∧ ∀ j ∈ T, ∀ f : Vec m, (∀ i, g i j → f i = 0) → q f = 0

def Valid (g : Table m n) (p r : ℕ) (q : Form m) : Prop :=
  (∀ P : ℚ[X], P.degree < p → q (evalVec m P) = 0) ∧ ∃ T, FreeOn g r q T

/-- A missing entry is determined by the other entries of its column
if all valid identities vanish and the added rectangle has this orientation. -/
theorem recover {x : Fin m} {y : Fin n} {f : Vec m}
    (h : Face g p r x y) (edge : ∀ i, g i y → f i = 0)
    (test : ∀ q, Valid g p r q → q f = 0) : f x = 0 := by
  obtain ⟨S,hs,_,hy,T,ht,meet⟩ := h
  have ok : Valid g p r (errorAt S x) := by
    constructor
    · intro P hp
      exact error_poly x (by rwa [hs])
    · refine ⟨T,ht,?_⟩
      intro j hj v hzero
      rw [error_zero x (fun i hi => hzero i ((meet j hj).2 i hi))]
      exact hzero x (meet j hj).1
  rw [← error_zero (f := f) (S := S) x (fun i hi => edge i (hy i hi))]
  exact test _ ok

#print axioms BipartiteSat.General.recover
end
end BipartiteSat.General
