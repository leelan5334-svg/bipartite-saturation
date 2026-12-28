import BipartiteSat.Anchor
import BipartiteSat.Simple

/-! Counting relative to a point of degree below four. These are identities
in the actual incidence matrix. Vertices outside every anchor neighbourhood
are charged separately. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y i j : Fin n}

structure Pivot (g : R n) (x : Fin n) : Prop where
  good : Good g
  least : ∀ i, deg g x ≤ deg g i
  other : ∀ j, deg g x ≤ deg (rev g) j
  low : deg g x < 4
  few : total g + 7 ≤ 5*n
  large : 1100 ≤ n

def cnt (g : R n) (x i : Fin n) := (N g i ∩ N g x).card
def zeroes (g : R n) (x : Fin n) := univ.filter fun i => cnt g x i = 0
def multi (g : R n) (x : Fin n) := univ.filter fun i => i ≠ x ∧ 2 ≤ cnt g x i
def penalty (g : R n) (x : Fin n) := ∑ i ∈ univ.erase x, (cnt g x i-1)
def living (g : R n) (x j : Fin n) := (N (rev g) j ∩ (zeroes g x)ᶜ).card
def slack (g : R n) (x : Fin n) := ∑ j ∈ (N g x)ᶜ, (living g x j-4)
def excess (g : R n) (x : Fin n) := ∑ j ∈ (N g x)ᶜ, (deg (rev g) j-4)
def extra (g : R n) (x : Fin n) := (N g x)ᶜ ∩ heavy (rev g)

@[simp] theorem mem_zeros : i ∈ zeroes g x ↔ cnt g x i = 0 := by simp [zeroes]
@[simp] theorem mem_multi : i ∈ multi g x ↔ i ≠ x ∧ 2 ≤ cnt g x i := by simp [multi]
@[simp] theorem mem_extra : j ∈ extra g x ↔ ¬g x j ∧ 4 < deg (rev g) j := by simp [extra]
@[simp] theorem cnt_self (g : R n) (x) : cnt g x x = deg g x := by simp [cnt,deg]

theorem positive_at (h : g x j) (e : g i j) : 1 ≤ cnt g x i :=
  card_pos.mpr ⟨j,mem_inter.mpr ⟨memN.mpr e,memN.mpr h⟩⟩

theorem pos_iff {i : Fin n} : i ∈ (zeroes g x)ᶜ ↔ 1 ≤ cnt g x i := by
  simp only [mem_compl,mem_zeros]
  omega

theorem charge_set {s t : Finset (Fin n)} {f : Fin n → ℕ} (sub : s ⊆ t)
    (h : ∀ i ∈ s, 1 ≤ f i) : s.card ≤ ∑ i ∈ t, f i := by
  simpa using (constant_lo h).trans (sum_mono f sub)

theorem multi_cost (g : R n) (x : Fin n) : (multi g x).card ≤ penalty g x := by
  apply charge_set
  · exact fun i h => mem_erase.mpr ⟨(mem_multi.mp h).1,mem_univ _⟩
  · intro i hi
    have := (mem_multi.mp hi).2
    omega

theorem extra_cost (g : R n) (x : Fin n) : (extra g x).card ≤ excess g x := by
  apply charge_set inter_subset_left
  intro j hj
  have := (mem_extra.mp hj).2
  omega

theorem outside_column (h : Pivot g x) (hy : y ∈ (N g x)ᶜ) :
    ∃ s ∈ N g x, co (rev g) y s = 4 := by
  obtain ⟨s,e,k⟩ := first_height h.good (show ¬g x y by simpa using hy) h.low
  exact ⟨s,memN.mpr e,k⟩

theorem core_inclusion (hs : j ∈ N g x) (y : Fin n) :
    N (rev g) y ∩ N (rev g) j ⊆ N (rev g) y ∩ (zeroes g x)ᶜ := by
  intro w hw
  obtain ⟨a,b⟩ := mem_inter.mp hw
  exact mem_inter.mpr ⟨a,pos_iff.mpr (positive_at (memN.mp hs) ((memN (g := rev g)).mp b))⟩

theorem living_four (h : Pivot g x) (hy : y ∈ (N g x)ᶜ) : 4 ≤ living g x y := by
  obtain ⟨s,hs,k⟩ := outside_column h hy
  exact k.ge.trans (card_le_card (core_inclusion hs y))

theorem outer_four (h : Pivot g x) (hy : y ∈ (N g x)ᶜ) : 4 ≤ deg (rev g) y :=
  (living_four h hy).trans (card_le_card inter_subset_left)

theorem columns_at_pivot (g : R n) (x : Fin n) (hp : 1 ≤ deg g x) :
    (∑ j ∈ N g x, deg (rev g) j) + (zeroes g x).card + 1 =
    n + deg g x + penalty g x := by
  have eq : (∑ i, cnt g x i) + (zeroes g x).card =
      n + ∑ i, (cnt g x i-1) := by
    rw [← unit_weight]
    conv_rhs => lhs; rw [show n = ∑ _ : Fin n, (1:ℕ) by simp]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [mem_zeros]
    split <;> omega
  have sum : (∑ i, cnt g x i) = ∑ j ∈ N g x, deg (rev g) j := by
    change inc g univ (N g x) = _
    rw [inc_swap,inc_all]
  have cut := add_sum_erase univ (fun i => cnt g x i-1) (mem_univ x)
  rw [cnt_self] at cut
  unfold penalty
  omega

theorem outside_identity (h : Pivot g x) :
    ∑ j ∈ (N g x)ᶜ, deg (rev g) j = (N g x)ᶜ.card*4 + excess g x := by
  rw [show (N g x)ᶜ.card*4 = ∑ _ ∈ (N g x)ᶜ, (4:ℕ) by simp,excess,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by have := outer_four h hi; omega

theorem surplus_parts (h : Pivot g x) :
    excess g x = slack g x + ∑ i ∈ zeroes g x, deg g i := by
  have hz : inc g (zeroes g x) (N g x)ᶜ = ∑ i ∈ zeroes g x, deg g i := by
    apply restrict_sum
    intro i hi j hj
    apply mem_compl.mpr
    intro e
    have := positive_at (memN.mp e) (memN.mp hj)
    have := mem_zeros.mp hi
    omega
  rw [← hz,inc_swap,inc,slack,excess,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hh := parts (N (rev g) j) (zeroes g x)
  have := living_four h hj
  unfold living deg at *
  omega

theorem ledger (h : Pivot g x) :
    penalty g x + excess g x + 6 ≤ 3*deg g x + (zeroes g x).card := by
  have e := split_total (rev g) (N g x)
  rw [total_rev,outside_identity h] at e
  have col := columns_at_pivot g x (min_positive h.good x)
  have d : deg g x + (N g x)ᶜ.card = n := compl_card _
  have := h.few
  omega

theorem small_budget (h : Pivot g x) :
    2 ≤ deg g x ∧ (zeroes g x).card ≤ 1 ∧
    penalty g x + 2*(zeroes g x).card + slack g x ≤ 3 ∧
    penalty g x + excess g x ≤ 3+(zeroes g x).card ∧
    (deg g x = 2 → penalty g x = 0 ∧ excess g x = 0 ∧ (zeroes g x).card = 0) := by
  have a := ledger h
  have b := surplus_parts h
  have c : (zeroes g x).card*deg g x ≤ ∑ i ∈ zeroes g x, deg g i :=
    constant_lo (fun i _ => h.least i)
  have lo := min_positive h.good x
  have up := h.low
  have eq : deg g x = 1 ∨ deg g x = 2 ∨ deg g x = 3 := by omega
  rcases eq with e|e|e <;> rw [e] at a c ⊢ <;> omega

theorem budget (h : Pivot g x) : (multi g x).card ≤ 3 ∧ excess g x ≤ 4 ∧ slack g x ≤ 3 := by
  have := multi_cost g x
  obtain ⟨_,_,_,_,_⟩ := small_budget h
  omega

#print axioms BipartiteSat.Five.surplus_parts
#print axioms BipartiteSat.Five.ledger
#print axioms BipartiteSat.Five.small_budget
end
end BipartiteSat.Five
