import BipartiteSat.Pivot

/-! A single label identifies the unique neighbour in the pivot set.
Any partner with a label at all must see the same label. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y i j v w : Fin n}

structure Tag (g : R n) (x v i : Fin n) : Prop where
  pivot : g x i
  edge : g v i
  one : cnt g x v = 1

theorem Tag.unique (h : Tag g x v i) (xj : g x j) (vj : g v j) : j = i := by
  have one : (N g v ∩ N g x).card = 1 := h.one
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have hi : i ∈ N g v ∩ N g x := mem_inter.mpr ⟨memN.mpr h.edge,memN.mpr h.pivot⟩
  have hj : j ∈ N g v ∩ N g x := mem_inter.mpr ⟨memN.mpr vj,memN.mpr xj⟩
  rw [hp,mem_singleton] at hi hj
  exact hj.trans hi.symm

theorem Tag.not_pivot (p : Pivot g x) (h : Tag g x v i) : v ≠ x := by
  intro e
  have := h.one
  rw [e,cnt_self] at this
  have := (small_budget p).1
  omega

theorem two_labels (h : g x i) (k : g x j) (wi : g w i) (wj : g w j)
    (ne : i ≠ j) : 2 ≤ cnt g x w := by
  apply one_lt_card.mpr
  exact ⟨i,mem_inter.mpr ⟨memN.mpr wi,memN.mpr h⟩,
    j,mem_inter.mpr ⟨memN.mpr wj,memN.mpr k⟩,ne⟩

theorem single_label (h : 1 ≤ cnt g x v) (hm : cnt g x v < 2) : ∃ i, Tag g x v i := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (N g v ∩ N g x).card from h)
  exact ⟨i,memN.mp (mem_inter.mp hi).2,memN.mp (mem_inter.mp hi).1,by omega⟩

theorem witness_label (p : Pivot g x) (hy : y ∈ (N g x)ᶜ)
    (hi : i ∈ N g x) (meet : co (rev g) y i = 4) :
    ∃ v, g v y ∧ Tag g x v i := by
  have cap := (budget p).1
  let C := N (rev g) y ∩ N (rev g) i
  have big : C.card = 4 := meet
  have notsub : ¬ C ⊆ multi g x := fun sub => by have := card_le_card sub; omega
  obtain ⟨v,hv,out⟩ := not_subset.mp notsub
  have a : g v y ∧ g v i := by simpa [C] using hv
  have ne : v ≠ x := by
    intro e
    subst v
    exact mem_compl.mp hy (memN.mpr a.1)
  have low : cnt g x v < 2 := lt_of_not_ge fun e => out (mem_multi.mpr ⟨ne,e⟩)
  have e := memN.mp hi
  have := positive_at e a.2
  exact ⟨v,a.1,⟨e,a.2,by omega⟩⟩

theorem alternative (p : Pivot g x) (hi : i ∈ N g x) :
    ∃ j v, Tag g x v j ∧ j ≠ i := by
  by_contra! none
  have all (y) (hy : y ∈ (N g x)ᶜ) : co (rev g) y i = 4 := by
    obtain ⟨s,hs,e⟩ := outside_column p hy
    obtain ⟨v,_,ht⟩ := witness_label p hy hs e
    rw [← none s v ht]
    exact e
  have count := one_anchor hi p.least p.other all
  have size := compl_card (N g x)
  have lo := (small_budget p).1
  have up := p.low
  unfold deg at lo up
  have hf := p.few
  rcases (show (N g x).card = 2 ∨ (N g x).card = 3 by omega) with e|e <;> rw [e] at count <;> omega

theorem seen (p : Pivot g x) (tag : Tag g x v i) (pos : 1 ≤ cnt g x w)
    (c : co g v w = 4) : g w i := by
  by_contra bad
  let A := N g v ∩ N g w
  have sub : A ⊆ (N g x)ᶜ := by
    intro j hj
    have a : g v j ∧ g w j := by simpa [A] using hj
    apply mem_compl.mpr
    intro hi
    have eq := tag.unique (memN.mp hi) a.1
    exact bad (eq ▸ a.2)
  have costly (j) (hj : j ∈ A) : 1 ≤ living g x j-4 := by
    have a : g v j ∧ g w j := by simpa [A] using hj
    by_contra! low
    obtain ⟨s,hs,meet⟩ := outside_column p (sub hj)
    have eq := eq_of_subset_of_card_le (core_inclusion hs j)
      (show living g x j ≤ co (rev g) j s by omega)
    have both {z} (e : g z j) (h : 1 ≤ cnt g x z) : g z s := by
      have m : z ∈ N (rev g) j ∩ (zeroes g x)ᶜ :=
        mem_inter.mpr ⟨memN.mpr e,pos_iff.mpr h⟩
      rw [← eq] at m
      exact (memN (g := rev g)).mp (mem_inter.mp m).2
    have e := tag.unique (memN.mp hs) (both a.1 tag.one.ge)
    exact bad (e ▸ both a.2 pos)
  have count : A.card ≤ slack g x := charge_set sub costly
  have big : A.card = 4 := c
  have := (budget p).2.2
  omega

theorem small_pair (p : Pivot g x) {v w : Fin n} (tag : Tag g x v i)
    (hw : g x j) (ne : j ≠ i) (wj : g w j) (meet : co g v w = 4) :
    w ∈ multi g x ∧ g w i := by
  have wi := seen p tag (positive_at hw wj) meet
  have d := co_large meet wj (fun vj => ne (tag.unique hw vj))
  have low := p.low
  have wx : w ≠ x := by intro e; subst w; omega
  exact ⟨mem_multi.mpr ⟨wx,two_labels hw tag.pivot wj wi ne⟩,wi⟩

#print axioms BipartiteSat.Five.alternative
#print axioms BipartiteSat.Five.seen
end
end BipartiteSat.Five
