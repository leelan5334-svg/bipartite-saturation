import BipartiteSat.Select

/-! Two possible shapes of the row guaranteed by the selection argument. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y i j k u v w : Fin n}

def core (g : R n) (x : Fin n) := insert x (multi g x)
@[simp] theorem mem_core : v ∈ core g x ↔ v=x ∨ v ∈ multi g x := mem_insert
@[simp] theorem core_card (g : R n) (x : Fin n) :
    (core g x).card = (multi g x).card + 1 := card_insert_of_notMem (by simp)

theorem cost_one (h : i ∈ multi g x) :
    (multi g x).card - 1 + (cnt g x i - 1) ≤ penalty g x := by
  let f := fun j => cnt g x j - 1
  have a : ((multi g x).erase i).card * 1 ≤ ∑ j ∈ (multi g x).erase i, f j := by
    apply constant_lo
    intro j hj
    have := (mem_multi.mp (mem_erase.mp hj).2).2
    unfold f
    omega
  rw [card_erase_of_mem h] at a
  have b : multi g x ⊆ univ.erase x :=
    fun j hj => mem_erase.mpr ⟨(mem_multi.mp hj).1,mem_univ _⟩
  have e := sum_mono f b
  rw [← add_sum_erase _ f h] at e
  change _ ≤ ∑ j ∈ univ.erase x, f j
  change (multi g x).card - 1 + f i ≤ _
  omega

theorem cost_two (h : u ∈ multi g x) (k : w ∈ multi g x) (ne : w ≠ u) :
    (cnt g x u-1) + (cnt g x w-1) ≤ penalty g x := by
  have sub : ({u,w} : Finset (Fin n)) ⊆ univ.erase x := by
    intro j hj
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rcases mem_insert.mp hj with rfl|e
    · exact (mem_multi.mp h).1
    · rw [mem_singleton.mp e]
      exact (mem_multi.mp k).1
  have hs := sum_mono (fun z => cnt g x z-1) sub
  simpa [penalty,Ne.symm ne] using hs

theorem triple_seen (xi : g x i) (xj : g x j) (xk : g x k)
    (wi : g w i) (wj : g w j) (wk : g w k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    3 ≤ cnt g x w := by
  have sub : ({i,j,k} : Finset (Fin n)) ⊆ N g w ∩ N g x := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp_all
  have low : ({i,j,k} : Finset (Fin n)).card = 3 := by
    simp [card_insert_of_notMem,ij,ik,jk]
  exact low.ge.trans (card_le_card sub)

theorem pair_in_core (xi : g x i) (xj : g x j) (ij : i ≠ j) :
    N (rev g) i ∩ N (rev g) j ⊆ core g x := by
  intro z hz
  have he : g z i ∧ g z j := by simpa using hz
  by_cases e : z=x
  · exact mem_core.mpr (.inl e)
  · exact mem_core.mpr (.inr (mem_multi.mpr ⟨e,two_labels xi xj he.1 he.2 ij⟩))

theorem tag_or_zero (wout : w ∉ core g x) (hz : (zeroes g x).card = 0) :
    ∃ i, Tag g x w i := by
  have e : w ∉ zeroes g x := by rw [card_eq_zero.mp hz]; simp
  have h : 1 ≤ cnt g x w := pos_iff.mp (mem_compl.mpr e)
  simp only [mem_core,not_or,mem_multi] at wout
  exact single_label h (lt_of_not_ge fun h' => wout.2 ⟨wout.1,h'⟩)

theorem missing_shape (p : Pivot g x) (hu : Hub g x u) (xk : g x k) (uk : ¬g u k) :
    (multi g x).card = 3 ∧ deg (rev g) k = 3 ∧
    (zeroes g x).card = 0 ∧ excess g x = 0 ∧
    (∀ w ∈ multi g x, w ≠ u → g w k) ∧ (∀ w ∈ multi g x, cnt g x w = 2) := by
  have d := (three p).ge.trans (p.other k)
  let T := (multi g x).erase u
  have sz : T.card = (multi g x).card-1 := card_erase_of_mem hu.multirow
  have sub : (N (rev g) k).erase x ⊆ T := by
    intro w hw
    obtain ⟨ne,e⟩ := mem_erase.mp hw
    have wk : g w k := (memN (g := rev g)).mp e
    have wu : w ≠ u := fun eq => uk (eq ▸ wk)
    refine mem_erase.mpr ⟨wu,mem_multi.mpr ⟨ne,?_⟩⟩
    have := positive_at xk wk
    by_contra! low
    exact uk (hu.sees w k ⟨xk,wk,by omega⟩)
  have hit : x ∈ N (rev g) k := memN.mpr xk
  have card : ((N (rev g) k).erase x).card = deg (rev g) k-1 := card_erase_of_mem hit
  have ub := card_le_card sub
  have m := multi_cost g x
  obtain ⟨_,_,a,b,_⟩ := small_budget p
  have size : (multi g x).card = 3 := by omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨size,by omega,by omega,by omega,?_,?_⟩
  · intro w hw ne
    have h : w ∈ T := mem_erase.mpr ⟨ne,hw⟩
    rw [← eq] at h
    exact (memN (g := rev g)).mp (mem_erase.mp h).2
  · intro w hw
    have := cost_one hw
    have := (mem_multi.mp hw).2
    omega

theorem full_shape (p : Pivot g x) (hu : Hub g x u) (full : N g x ⊆ N g u) :
    cnt g x u = 3 ∧ (multi g x).card ≤ 2 ∧
    (zeroes g x).card = 0 ∧ excess g x ≤ 1 ∧
    (multi g x).card + excess g x ≤ 2 := by
  have h : cnt g x u = 3 := by
    rw [cnt,inter_eq_right.mpr full]
    exact three p
  have := cost_one hu.multirow
  have := card_pos.mpr ⟨u,hu.multirow⟩
  obtain ⟨_,_,a,b,_⟩ := small_budget p
  exact ⟨h,by omega,by omega,by omega,by omega⟩

#print axioms BipartiteSat.Five.missing_shape
#print axioms BipartiteSat.Five.full_shape
end
end BipartiteSat.Five
