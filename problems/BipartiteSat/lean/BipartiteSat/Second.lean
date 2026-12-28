import BipartiteSat.Reach

namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y w : Fin n}

theorem mate_cost (g : R n) (y : Fin n) :
    4*(mates (rev g) y).card + deg (rev g) y ≤ ∑ i ∈ N (rev g) y, deg g i := by
  let M := mates (rev g) y
  let S := N (rev g) y
  have a : M.card*4 ≤ inc (rev g) M S := by
    apply constant_lo
    intro j hj
    change 4 ≤ co (rev g) j y
    rw [co_comm]
    exact (mem_mates.mp hj).2.ge
  rw [← inc_swap g S M] at a
  have b : S.card ≤ inc g S Mᶜ := by
    apply outside_charge
    intro v hv
    exact ⟨y,mem_compl.mpr (by simp [M]),by simpa [S] using hv⟩
  have e := inc_split g S M
  change 4*M.card + S.card ≤ ∑ i ∈ S, deg g i
  omega

/-- Each nonedge at a vertex w of degree four can be reached through
one of at most four rows, or through a right partner of a neighbour. -/
theorem partner_cover (h : Good g) (hw : g w y) (dw : deg g w = 4)
    (budget : ∑ i ∈ N (rev g) y, (deg g i-4) ≤ 1600000000)
    (small : ∀ v, g w v → v ≠ y → deg (rev g) v ≤ 100000000) :
    n ≤ 4*(4+1600000000) + (mates (rev g) y).card + 4*(100000000*100000000*4) := by
  let S := insert w (mates g w)
  let A := S.biUnion (N g)
  let B := ((N g w).erase y).biUnion (mates (rev g))
  have bound (i) (hi : i ∈ S) : deg g i ≤ 4 + 1600000000 := by
    have hiy : i ∈ N (rev g) y := by
      change i ∈ insert w (mates g w) at hi
      rcases mem_insert.mp hi with e|h'
      · subst i
        exact memN.mpr hw
      have he := sub_of_eq dw (mem_mates.mp h').2 (memN.mpr hw)
      simpa using he
    have h₁ := (one_le_sum (f := fun i => deg g i-4) hiy).trans budget
    omega
  have a : A.card ≤ 4 * (4+1600000000) := by
    have ha : A.card ≤ S.card*(4+1600000000) :=
      card_biUnion_le.trans (constant_hi (f := fun i => (N g i).card) bound)
    exact ha.trans (Nat.mul_le_mul_right _ (small_family h.right dw))
  have b : B.card ≤ 4 * (100000000*100000000*4) := by
    have hb : B.card ≤ ((N g w).erase y).card*(100000000*100000000*4) := by
      apply card_biUnion_le.trans
      apply constant_hi
      intro i hi
      exact mate_bounded h.left (small i (memN.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1)
    exact hb.trans (Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans dw.le))
  have sub : univ ⊆ A ∪ mates (rev g) y ∪ B := by
    intro j _
    by_cases hj : g w j
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨w,mem_insert_self _ _,memN.mpr hj⟩))
    rcases h.fill w j hj with ⟨i,ij,e⟩|⟨v,wv,e⟩
    · have ne : i ≠ w := by intro eq; subst i; contradiction
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨i,mem_insert_of_mem (mem_mates.mpr ⟨ne,e⟩),memN.mpr ij⟩))
    · have hmem : j ∈ mates (rev g) v := by
        have ne : j ≠ v := by intro eq; subst j; exact hj wv
        exact mem_mates.mpr ⟨ne,(co_comm _ _ _).trans e⟩
      by_cases ev : v=y
      · subst v; exact mem_union_left _ (mem_union_right _ hmem)
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨v,mem_erase.mpr ⟨ev,memN.mpr wv⟩,hmem⟩)
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at h₁
  have h₂ := card_union_le A (mates (rev g) y)
  omega

theorem second (h : Good g) (hm : High g) (hn : 1000000000000000000 ≤ n)
    (budget : ∑ i ∈ N (rev g) y, (deg g i-4) ≤ 1600000000)
    (hw : g w y) (dw : deg g w = 4) :
    ∃ v ∈ hot (rev g) 100000000, v ≠ y ∧ g w v := by
  by_contra! bad
  have small (v) (hv : g w v) (ne : v ≠ y) : deg (rev g) v ≤ 100000000 := by
    by_contra! he
    exact bad v (mem_hot.mpr he) ne hv
  have a := partner_cover h hw dw budget small
  have b := mate_cost g y
  rw [extra_budget hm] at b
  have c := degree_bound (rev g) y
  change 4*(mates (rev g) y).card + deg (rev g) y ≤
    4*deg (rev g) y + ∑ i ∈ N (rev g) y, (deg g i-4) at b
  omega

theorem outside_degree (h : Good g) (hm : High g) (hn : 1000000000000000000 ≤ n)
    (budget : ∑ i ∈ N (rev g) y, (deg g i-4) ≤ 1600000000) :
    deg (rev g) y ≤ 1600000000 + (hot (rev g) 100000000).card*4 := by
  let L := (N (rev g) y).filter fun i => 4 < deg g i
  let T := (hot (rev g) 100000000).erase y
  have left : L.card ≤ 1600000000 := by
    have le : L.card * 1 ≤ ∑ i ∈ L, (deg g i-4) :=
      constant_lo fun i hi => by have := (mem_filter.mp hi).2; omega
    rw [Nat.mul_one] at le
    exact le.trans ((sum_mono _ (filter_subset _ _)).trans budget)
  let D := T.biUnion (fun v => shared (rev g) y v)
  have right : D.card ≤ (hot (rev g) 100000000).card*4 := by
    have le : D.card ≤ T.card*4 := by
      apply card_biUnion_le.trans
      apply constant_hi
      intro i hi
      exact h.right y i (Ne.symm (mem_erase.mp hi).1)
    exact le.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
  apply le_trans _ (Nat.add_le_add left right)
  apply card_or
  intro i hi
  by_cases big : 4 < deg g i
  · exact .inl (mem_filter.mpr ⟨hi,big⟩)
  have eq := le_antisymm (le_of_not_gt big) (hm i)
  have e : g i y := (memN (g := rev g)).mp hi
  obtain ⟨v,hv,vne,iv⟩ := second h hm hn budget e eq
  exact .inr (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨vne,hv⟩,mem_shared.mpr ⟨e,iv⟩⟩)

theorem few_missed (h : Good g) (hm : High g) (s : total g + 5 ≤ 5*n)
    (hn : 1000000000000000000 ≤ n) : 100*(missed g).card < n := by
  by_contra! big
  obtain ⟨x,hx,dx⟩ := pick_four h hm s hn big
  have a := outside_bound h hx dx
  have b := outside_surplus hm s dx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (outside g x).card by omega)
  have budget : ∑ i ∈ N (rev g) y, (deg g i-4) ≤ 1600000000 := by
    apply (sum_mono (fun i => deg g i-4) (disjoint_out hy)).trans
    omega
  have reach := shadow h y
  rw [extra_budget hm] at reach
  have d := outside_degree h hm hn budget
  unfold deg at d
  have high := hot_count (rev g) 100000000
  rw [total_rev] at high
  omega

#print axioms BipartiteSat.Five.second
#print axioms BipartiteSat.Five.few_missed
end
end BipartiteSat.Five
