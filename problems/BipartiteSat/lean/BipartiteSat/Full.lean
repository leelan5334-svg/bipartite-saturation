import BipartiteSat.Missing

/-! When the selected hub sees all three pivot neighbours, both missing
label edges of a single row cannot be explained by the single unit left. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y i j k u v w : Fin n}

theorem core_pair (p : Pivot g x) (hu : Hub g x u) (full : N g x ⊆ N g u)
    (xi : g x i) (xj : g x j) (ij : i ≠ j) : co (rev g) i j ≤ 3 := by
  have m := (full_shape p hu full).2.1
  apply (card_le_card (pair_in_core xi xj ij)).trans
  rw [core_card]
  omega

theorem alternatives (p : Pivot g x) (hu : Hub g x u) (full : N g x ⊆ N g u)
    (tag : Tag g x v i) (bad : co g v u ≠ 4) (xj : g x j) (ji : j ≠ i) :
    (∃ w ∈ (multi g x).erase u, g w i ∧ g w j) ∨
    (∃ z ∈ extra g x, g v z ∧ co (rev g) j z = 4) := by
  have missing : ¬g v j := fun vj => ji (tag.unique xj vj)
  rcases p.good.fill v j missing with ⟨w,wj,c⟩|⟨z,vz,c⟩
  · obtain ⟨mw,wi⟩ := small_pair p tag xj ji wj c
    have wu : w ≠ u := by intro e; subst w; contradiction
    exact .inl ⟨w,mem_erase.mpr ⟨wu,mw⟩,wi,wj⟩
  · have high := co_large (g := rev g) c vz missing
    have out : ¬ g x z := by
      intro xz
      have := core_pair p hu full xj tag.pivot ji
      rw [tag.unique xz vz] at c
      omega
    exact .inr ⟨z,mem_extra.mpr ⟨out,high⟩,vz,c⟩

private theorem same_choice {s : Finset (Fin n)} {a b : Fin n}
    (h : s.card ≤ 1) (ha : a ∈ s) (hb : b ∈ s) : a = b :=
  card_le_one.mp h a ha b hb

private theorem partner_erased (p : Pivot g x) (hu : Hub g x u) (full : N g x ⊆ N g u)
    (ez : y ∈ extra g x) (vy : g v y) (nv : ¬g v j)
    (c : co (rev g) j y = 4) : (N (rev g) y).erase v ⊆ N (rev g) j := by
  let L := N (rev g) j ∩ N (rev g) y
  have sub : L ⊆ (N (rev g) y).erase v := by
    intro q hq
    obtain ⟨a,b⟩ := mem_inter.mp hq
    have qv : q ≠ v := by
      intro e
      subst q
      exact nv ((memN (g := rev g)).mp a)
    exact mem_erase.mpr ⟨qv,b⟩
  have bound : deg (rev g) y-4 ≤ excess g x :=
    one_le_sum (f := fun k => deg (rev g) k-4) (mem_inter.mp ez).1
  have low := (full_shape p hu full).2.2.2.1
  have high : L.card = 4 := c
  have size : ((N (rev g) y).erase v).card = deg (rev g) y-1 := card_erase_of_mem (memN.mpr vy)
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [← eq]
  exact inter_subset_left

theorem tight (p : Pivot g x) (hu : Hub g x u) (full : N g x ⊆ N g u)
    (tag : Tag g x v i) : co g v u = 4 := by
  by_contra bad
  have pi : i ∈ N g x := memN.mpr tag.pivot
  have two : 2 ≤ ((N g x).erase i).card := by
    rw [card_erase_of_mem pi]
    have d : (N g x).card = 3 := three p
    omega
  obtain ⟨j,hj,k,hk,jk⟩ := two_members two
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  have xj := memN.mp hj
  have xk := memN.mp hk
  have ch₁ := alternatives p hu full tag bad xj ji
  have ch₂ := alternatives p hu full tag bad xk ki
  obtain ⟨cost,_,_,_,tally⟩ := full_shape p hu full
  have bound : ((multi g x).erase u).card + (extra g x).card ≤ 1 := by
    rw [card_erase_of_mem hu.multirow]
    have := extra_cost g x
    have := card_pos.mpr ⟨u,hu.multirow⟩
    omega
  rcases ch₁ with ⟨w,hw,wi,wj⟩|⟨y,hy,vy,ej⟩ <;>
    rcases ch₂ with ⟨q,hq,_,qk⟩|⟨z,hz,_,ek⟩
  · have eq := same_choice (by omega) hw hq
    subst q
    have := triple_seen tag.pivot xj xk wi wj qk ji.symm ki.symm jk
    have := cost_two hu.multirow (mem_erase.mp hw).2 (mem_erase.mp hw).1
    have := (small_budget p).2.2.1
    omega
  · have := card_pos.mpr ⟨w,hw⟩
    have := card_pos.mpr ⟨z,hz⟩
    omega
  · have := card_pos.mpr ⟨y,hy⟩
    have := card_pos.mpr ⟨q,hq⟩
    omega
  · have eq := same_choice (by omega) hy hz
    subst z
    have hj' := partner_erased p hu full hy vy (fun e => ji (tag.unique xj e)) ej
    have hk' := partner_erased p hu full hy vy (fun e => ki (tag.unique xk e)) ek
    have sub : (N (rev g) y).erase v ⊆ N (rev g) j ∩ N (rev g) k :=
      subset_inter hj' hk'
    have hh := (card_le_card sub).trans (core_pair p hu full xj xk jk)
    rw [card_erase_of_mem (show v ∈ N (rev g) y from memN.mpr vy)] at hh
    have high := (mem_extra.mp hy).2
    unfold deg at high
    omega

theorem full_impossible (p : Pivot g x) (hu : Hub g x u) (full : N g x ⊆ N g u) : False := by
  let T := core g x
  obtain ⟨_,hm,hz,_,_⟩ := full_shape p hu full
  have tc : T.card ≤ 3 := by unfold T; rw [core_card]; omega
  have ut : u ∈ T := mem_core.mpr (.inr hu.multirow)
  have base : (T.card-1)*3 ≤ ∑ v ∈ T.erase u, deg g v := by
    rw [← card_erase_of_mem ut]
    exact constant_lo (fun i _ => (three p).ge.trans (p.least i))
  have inside : Tᶜ.card*4 ≤ inc g Tᶜ (N g u) := by
    apply constant_lo
    intro v hv
    obtain ⟨i,tag⟩ := tag_or_zero (mem_compl.mp hv) hz
    exact (tight p hu full tag).ge
  have paid : (N g u)ᶜ.card ≤ inc g Tᶜ (N g u)ᶜ := by
    rw [inc_swap]
    apply outside_charge
    intro j hj
    have hx : j ∈ (N g x)ᶜ := mem_compl.mpr fun e => mem_compl.mp hj (full e)
    have big : 4 ≤ (N (rev g) j).card := outer_four p hx
    have ns : ¬ N (rev g) j ⊆ T := fun h => by have := card_le_card h; omega
    obtain ⟨i,hi,nt⟩ := not_subset.mp ns
    exact ⟨i,mem_compl.mpr nt,memN.mp hi⟩
  have a := split_total g T
  rw [← add_sum_erase _ _ ut] at a
  have b := inc_split g Tᶜ (N g u)
  have c := compl_card T
  have d : deg g u + (N g u)ᶜ.card = n := compl_card _
  have := p.few
  omega

theorem pivot_impossible (p : Pivot g x) : False := by
  obtain ⟨u,hu⟩ := hub p
  by_cases full : N g x ⊆ N g u
  · exact full_impossible p hu full
  obtain ⟨k,hk,hk'⟩ := not_subset.mp full
  exact missing_impossible p hu (memN.mp hk) (mt memN.mpr hk')

#print axioms BipartiteSat.Five.tight
#print axioms BipartiteSat.Five.full_impossible
#print axioms BipartiteSat.Five.pivot_impossible
end
end BipartiteSat.Five
