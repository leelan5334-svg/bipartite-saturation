import BipartiteSat.Labels

/-! One regular column determines a single row covering every label. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y i j u v w : Fin n}

structure Regular (g : R n) (x y : Fin n) : Prop where
  out : y ∈ (N g x)ᶜ
  four : deg (rev g) y = 4
  isolated : ∀ z ∈ extra g x, co (rev g) y z ≠ 4

theorem extra_small (p : Pivot g x) (hy : y ∈ extra g x) : deg (rev g) y ≤ 8 := by
  have h : deg (rev g) y-4 ≤ excess g x :=
    one_le_sum (f := fun j => deg (rev g) j-4) (mem_inter.mp hy).1
  have := (budget p).2.1
  omega

theorem clean_column (p : Pivot g x) :
    ∃ y, Regular g x y ∧
      ∀ u ∈ multi g x, g u y → ∀ w ∈ multi g x, g w y → w = u := by
  let J := multi g x
  let E := extra g x
  let D := E.biUnion (mates (rev g))
  let C := collision g J
  have j : J.card ≤ 3 := (budget p).1
  have k : E.card ≤ 4 := (extra_cost g x).trans (budget p).2.1
  have c : C.card ≤ 36 := (collision_bound p.good.left J).trans
    (Nat.mul_le_mul_right 4 (Nat.mul_le_mul j j))
  have d : D.card ≤ 1024 := by
    have le : D.card ≤ E.card*(8*8*4) :=
      card_biUnion_le.trans (constant_hi fun z hz => mate_bounded p.good.left (extra_small p hz))
    omega
  have bad : (E ∪ C ∪ D).card ≤ 1064 := by
    have := card_union_le E C
    have := card_union_le (E ∪ C) D
    omega
  have out : ¬(N g x)ᶜ ⊆ E ∪ C ∪ D := by
    intro sub
    have := card_le_card sub
    have := compl_card (N g x)
    have a := p.low
    unfold deg at a
    have := p.large
    omega
  obtain ⟨y,hy,good⟩ := not_subset.mp out
  have noE : y ∉ E := fun e => good (mem_union_left _ (mem_union_left _ e))
  have noC : y ∉ C := fun e => good (mem_union_left _ (mem_union_right _ e))
  have noD : y ∉ D := fun e => good (mem_union_right _ e)
  have size : deg (rev g) y = 4 :=
    le_antisymm (le_of_not_gt (fun h => noE (mem_inter.mpr ⟨hy,mem_heavy.mpr h⟩))) (outer_four p hy)
  refine ⟨y,⟨hy,size,?_⟩,?_⟩
  · intro z hz meet
    have ne : y ≠ z := by intro e; subst z; exact noE hz
    exact noD (mem_biUnion.mpr ⟨z,hz,mem_mates.mpr ⟨ne,(co_comm _ _ _).trans meet⟩⟩)
  · intro u hu uy w hw wy
    by_contra ne
    exact noC (hit_collision hw hu ne wy uy)

theorem regular_of_zero (p : Pivot g x) (zero : excess g x = 0) (hy : y ∈ (N g x)ᶜ) :
    Regular g x y := by
  have no (z) (hz : z ∈ extra g x) : False := by
    have := extra_cost g x
    have := card_pos.mpr ⟨z,hz⟩
    omega
  have low : deg (rev g) y ≤ 4 :=
    le_of_not_gt fun e => no y (mem_inter.mpr ⟨hy,mem_heavy.mpr e⟩)
  exact ⟨hy,le_antisymm low (outer_four p hy),fun z hz => (no z hz).elim⟩

theorem force_multi (p : Pivot g x) (r : Regular g x y)
    (hi : i ∈ N g x) (meet : co (rev g) y i = 4)
    (tag : Tag g x v j) (ne : j ≠ i) :
    ∃ w ∈ multi g x, g w y ∧ g w i ∧ g w j ∧ co g v w = 4 := by
  have sub := sub_of_eq r.four meet
  have all (a) (e : g a y) : g a i := (memN (g := rev g)).mp (sub (memN.mpr e))
  have xi := memN.mp hi
  have missing : ¬g v y := fun e => ne.symm (tag.unique xi (all v e))
  rcases p.good.fill v y missing with ⟨w,wy,eq⟩|⟨z,vz,eq⟩
  · have wi := all w wy
    obtain ⟨m,wj⟩ := small_pair p tag xi ne.symm wi eq
    exact ⟨w,m,wy,wi,wj,eq⟩
  · have high := co_large (g := rev g) eq vz missing
    have xz : g x z := by
      by_contra hz
      exact r.isolated z (mem_extra.mpr ⟨hz,high⟩) eq
    have z_eq : z = j := tag.unique xz vz
    obtain ⟨w,wy,tag'⟩ := witness_label p r.out hi meet
    have wz : g w z := (memN (g := rev g)).mp ((sub_of_eq r.four eq) (memN.mpr wy))
    exact (ne (z_eq.symm.trans (tag'.unique xz wz))).elim

structure Hub (g : R n) (x u : Fin n) : Prop where
  multirow : u ∈ multi g x
  sees : ∀ v j, Tag g x v j → g u j

theorem hub (p : Pivot g x) : ∃ u, Hub g x u := by
  obtain ⟨y,r,unique⟩ := clean_column p
  obtain ⟨i,hi,meet⟩ := outside_column p r.out
  obtain ⟨j,v,tag,ne⟩ := alternative p hi
  obtain ⟨u,mu,uy,ui,_,_⟩ := force_multi p r hi meet tag ne
  refine ⟨u,mu,?_⟩
  intro w s ts
  by_cases eq : s=i
  · exact eq.symm ▸ ui
  · obtain ⟨q,mq,qy,_,qs,_⟩ := force_multi p r hi meet ts eq
    exact unique u mu uy q mq qy ▸ qs

theorem three (p : Pivot g x) : deg g x = 3 := by
  obtain ⟨u,hu⟩ := hub p
  have h₀ := (card_pos.mpr ⟨u,hu.multirow⟩).trans_le (multi_cost g x)
  have hb := small_budget p
  have := p.low
  omega

#print axioms BipartiteSat.Five.clean_column
#print axioms BipartiteSat.Five.force_multi
#print axioms BipartiteSat.Five.hub
#print axioms BipartiteSat.Five.three
end
end BipartiteSat.Five
