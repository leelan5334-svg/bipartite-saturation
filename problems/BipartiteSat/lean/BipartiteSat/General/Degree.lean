import BipartiteSat.General.Rectangles

/-! Degree criteria for the construction and a circulant regular block. -/
namespace BipartiteSat.General
open Finset
open scoped Classical
noncomputable section
variable {m n p r k d : ℕ} {g : Table m n}

def nbr (g : Table m n) (i : Fin m) : Finset (Fin n) := univ.filter fun j => g i j
@[simp] theorem mem_nbr {x : Fin m} {y : Fin n} : y ∈ nbr g x ↔ g x y := by simp [nbr]

def deg (g : Table m n) (i : Fin m) : ℕ := (nbr g i).card

theorem edge_count (g : Table m n) : (edges g).card = ∑ i, deg g i := by
  let f := fun i : Fin m => (nbr g i).image (fun j => (i,j))
  have eq : edges g = univ.biUnion f := by
    ext ⟨i,j⟩
    simp [f]
  rw [eq,card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ fun _ _ e => congrArg Prod.snd e
  · intro i _ k _ h
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hi hk
    simp [f] at hi hk
    grind

theorem no_copy (H : Finset (Fin m)) (size : H.card ≤ p)
    (cap : ∀ i ∉ H, deg g i ≤ r) : ¬copy g (p+1) (r+1) := by
  rintro ⟨S,T,hs,ht,ok⟩
  obtain ⟨i,hi,nh⟩ := exists_mem_notMem_of_card_lt_card (show H.card < S.card by omega)
  have sub : T ⊆ nbr g i := fun j hj => mem_nbr.mpr (ok i hi j hj)
  have := (card_le_card sub).trans (cap i nh)
  omega

theorem full_face {x : Fin m} {y : Fin n} (H : Finset (Fin m)) (size : H.card=p)
    (full : ∀ i ∈ H, ∀ j, g i j) (degree : deg g x=r) (hn : ¬g x y) :
    Face g p r x y :=
  ⟨H,size,fun hi => hn (full x hi y),fun i hi => full i hi y,
   nbr g x,degree,fun j hj => ⟨mem_nbr.mp hj,fun i hi => full i hi j⟩⟩

def Regular (c : Table d d) (k : ℕ) :=
  (∀ i, deg c i=k) ∧ ∀ j, deg (tr c) j=k

theorem regular_exists (h : k ≤ d) : ∃ c : Table d d, Regular c k := by
  by_cases zero : d = 0
  · subst d
    exact ⟨fun _ _ => False,fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩
  let : NeZero d := ⟨zero⟩
  obtain ⟨A,_,size⟩ := exists_subset_card_eq (show k ≤ (univ : Finset (Fin d)).card by simpa)
  let c : Table d d := fun i j => j-i ∈ A
  refine ⟨c,?_,?_⟩
  · intro i
    have eq : nbr c i = A.image (fun a => a+i) := by
      ext j
      rw [mem_nbr,mem_image]
      change j-i ∈ A ↔ _
      exact ⟨fun hj => ⟨j-i,hj,sub_add_cancel j i⟩,by
        rintro ⟨a,ha,rfl⟩
        simpa⟩
    rw [deg,eq,card_image_of_injective _ (fun _ _ h => add_right_cancel h),size]
  · intro j
    have eq : nbr (tr c) j = A.image (fun a => j-a) := by
      ext i
      rw [mem_nbr,mem_image]
      change j-i ∈ A ↔ _
      exact ⟨fun hi => ⟨j-i,hi,sub_sub_cancel j i⟩,by
        rintro ⟨a,ha,rfl⟩
        simpa⟩
    rw [deg,eq,card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h),size]

#print axioms BipartiteSat.General.edge_count
#print axioms BipartiteSat.General.regular_exists
end
end BipartiteSat.General
