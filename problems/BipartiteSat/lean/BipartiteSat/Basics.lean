import BipartiteSat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Neighbourhoods and incidence counts for the unordered K_{2,5} problem. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
abbrev R (n : ℕ) := Fin n → Fin n → Prop
abbrev rev {n : ℕ} (g : R n) : R n := fun i j => g j i
variable {n : ℕ} {g : R n} {x y z w : Fin n}
def N (g : R n) (x : Fin n) := univ.filter (g x)
def deg (g : R n) (x : Fin n) := (N g x).card
def co (g : R n) (x z : Fin n) := ((N g x) ∩ (N g z)).card
def total (g : R n) := ∑ x, deg g x
def Cap (g : R n) := ∀ x z, x ≠ z → co g x z ≤ 4
def High (g : R n) := ∀ x, 4 ≤ deg g x
def Hit (g : R n) (x y : Fin n) := ∃ z, g z y ∧ co g x z = 4
structure Good (g : R n) : Prop where
  left : Cap g
  right : Cap (rev g)
  fill : ∀ x y, ¬g x y → Hit g x y ∨ Hit (rev g) y x

theorem Good.flip (h : Good g) : Good (rev g) :=
  ⟨h.right,h.left,fun i j hne => (h.fill j i hne).symm⟩

@[simp] theorem memN : y ∈ N g x ↔ g x y := by simp [N]
@[simp] theorem double_rev (g : R n) : rev (rev g) = g := rfl
@[simp] theorem rev_apply (g : R n) (x y) : rev g x y ↔ g y x := Iff.rfl

theorem co_comm (g : R n) (x z) : co g x z = co g z x := by
  rw [co,co,inter_comm]

theorem co_le (g : R n) (x z) : co g x z ≤ deg g x :=
  card_le_card inter_subset_left

theorem degree_bound (g : R n) (x) : deg g x ≤ n := by
  simpa [deg] using (card_le_card (subset_univ (N g x)))

theorem sub_of_eq (dx : deg g x = 4) (h : co g x z = 4) : N g x ⊆ N g z := by
  have e : N g x ∩ N g z = N g x :=
    eq_of_subset_of_card_le inter_subset_left (show deg g x ≤ co g x z by omega)
  exact e ▸ inter_subset_right (s₁ := N g x) (s₂ := N g z)

theorem co_large (h : co g x z = 4) (a : g z y) (b : ¬g x y) : 5 ≤ deg g z := by
  have sub : insert y (N g x ∩ N g z) ⊆ N g z := insert_subset (memN.mpr a) inter_subset_right
  have e := card_le_card sub
  rw [card_insert_of_notMem (by simp [b])] at e
  change co g x z + 1 ≤ deg g z at e
  omega

theorem common_ne (h : co g x z = 4) : ∃ y, g x y ∧ g z y := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N g x ∩ N g z).card from
    (by change 0 < co g x z; omega))
  exact ⟨y,by simpa using hy⟩

theorem first_height (h : Good g) (b : ¬g x y) (dx : deg g x < 4) :
    Hit (rev g) y x := by
  rcases h.fill x y b with ⟨u,_,e⟩|q
  · have := co_le g x u
    omega
  · exact q

theorem min_positive (h : Good g) (x : Fin n) : 1 ≤ deg g x := by
  by_contra! zero
  have none (j : Fin n) : ¬g x j := fun hj =>
    zero.not_ge (card_pos.mpr ⟨j,memN.mpr hj⟩)
  obtain ⟨v,hv,_⟩ := first_height h (none x) (by omega)
  exact none v hv

/-! Linear counting helpers. -/
section Counting
variable {α β : Type*} {s t : Finset α} {f : α → ℕ} {k : ℕ}

theorem constant_lo (h : ∀ x ∈ s, k ≤ f x) : s.card * k ≤ ∑ x ∈ s, f x := by
  simpa using sum_le_sum h

theorem constant_hi (h : ∀ x ∈ s, f x ≤ k) : ∑ x ∈ s, f x ≤ s.card * k := by
  simpa using sum_le_sum h

theorem sum_mono (f : α → ℕ) (h : s ⊆ t) : ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

theorem cover {U : Finset β} {A : α → Finset β}
    (h : ∀ y ∈ U, ∃ x ∈ s, y ∈ A x) : U.card ≤ ∑ x ∈ s, (A x).card :=
  (card_le_card (show U ⊆ s.biUnion A from fun y hy => mem_biUnion.mpr (h y hy))).trans
    card_biUnion_le

theorem cover_const {U : Finset β} {A : α → Finset β}
    (h : ∀ y ∈ U, ∃ x ∈ s, y ∈ A x) (bound : ∀ x ∈ s, (A x).card ≤ k) :
    U.card ≤ s.card * k := (cover h).trans (constant_hi bound)

theorem card_split {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    s.card + sᶜ.card = Fintype.card α := by
  rw [card_compl]
  exact Nat.add_sub_of_le (card_le_univ _)

theorem sum_split {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x + ∑ x ∈ sᶜ, f x = ∑ x, f x := sum_add_sum_compl _ _

theorem card_or {U A B : Finset α}
    (h : ∀ x ∈ U, x ∈ A ∨ x ∈ B) : U.card ≤ A.card + B.card :=
  (card_le_card (show U ⊆ A ∪ B from fun x hx => mem_union.mpr (h x hx))).trans
    (card_union_le A B)

theorem common_count {U : Finset α} (p : α → Prop) :
    ∑ x ∈ U, (if p x then (1:ℕ) else 0) = (U.filter p).card := by
  rw [← sum_filter]
  simp

end Counting

theorem compl_card (s : Finset (Fin n)) : s.card + sᶜ.card = n := by
  simp

theorem split_total (g : R n) (s : Finset (Fin n)) :
    ∑ x ∈ s, deg g x + ∑ x ∈ sᶜ, deg g x = total g := sum_add_sum_compl s (deg g)

def inc (g : R n) (s t : Finset (Fin n)) :=
  ∑ x ∈ s, (N g x ∩ t).card

theorem inc_swap (g : R n) (s t : Finset (Fin n)) : inc g s t = inc (rev g) t s := by
  have form (f : R n) (A B : Finset (Fin n)) :
      inc f A B = ∑ i ∈ A, ∑ j ∈ B, if f i j then (1:ℕ) else 0 := by
    apply sum_congr rfl
    intro i _
    rw [common_count]
    congr 1
    ext x
    simp [and_comm]
  rw [form,form,sum_comm]

theorem inc_le (g : R n) (s t : Finset (Fin n)) : inc g s t ≤ ∑ x ∈ s, deg g x :=
  sum_le_sum fun _ _ => card_le_card inter_subset_left

theorem inc_all (g : R n) (s : Finset (Fin n)) :
    inc g s univ = ∑ x ∈ s, deg g x := by simp [inc,deg]

theorem parts (s t : Finset (Fin n)) : (s ∩ t).card + (s ∩ tᶜ).card = s.card := by
  rw [show s ∩ tᶜ = s \ t by ext i; simp]
  exact card_inter_add_card_sdiff s t

theorem inc_split (g : R n) (s t : Finset (Fin n)) :
    inc g s t + inc g s tᶜ = ∑ x ∈ s, deg g x := by
  unfold inc
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => parts (N g i) t

@[simp] theorem total_rev (g : R n) : total (rev g) = total g := by
  unfold total
  rw [← inc_all,inc_swap,inc_all]

theorem total_deficit (g : R n) (k : ℕ) :
    total g + (∑ x, (k - deg g x)) = k*n + ∑ x, (deg g x - k) := by
  unfold total
  rw [← sum_add_distrib,show k*n = ∑ _ : Fin n, k by simp [mul_comm],← sum_add_distrib]
  exact sum_congr rfl fun x _ => by omega

end
end BipartiteSat.Five
