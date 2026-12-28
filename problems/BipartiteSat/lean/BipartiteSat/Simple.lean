import BipartiteSat.Second

/-! There is an edge between two degree-four vertices having only
one high-degree neighbour each. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y : Fin n}

def special (g : R n) :=
  univ.filter fun i => deg g i = 4 ∧ (N g i ∩ heavy (rev g)).card = 1

@[simp] theorem mem_special : x ∈ special g ↔
    deg g x = 4 ∧ (N g x ∩ heavy (rev g)).card = 1 := by simp [special]

theorem unit_weight (s : Finset (Fin n)) :
    ∑ i : Fin n, (if i ∈ s then (1:ℕ) else 0) = s.card := by
  rw [← sum_filter,show univ.filter (fun i => i ∈ s) = s by ext; simp]
  simp

theorem only_high (hx : x ∈ special g) :
    ∃ v, g x v ∧ 4 < deg (rev g) v ∧ ∀ w, g x w → 4 < deg (rev g) w → w = v := by
  obtain ⟨v,hv⟩ := card_eq_one.mp (mem_special.mp hx).2
  have kv : v ∈ N g x ∩ heavy (rev g) := hv.symm ▸ mem_singleton_self v
  obtain ⟨e,d⟩ := mem_inter.mp kv
  refine ⟨v,memN.mp e,mem_heavy.mp d,?_⟩
  intro w ew dw
  have hw : w ∈ N g x ∩ heavy (rev g) := mem_inter.mpr ⟨memN.mpr ew,mem_heavy.mpr dw⟩
  rwa [hv,mem_singleton] at hw

theorem mass_heavy (g : R n) (high : High g) (sm : total g + 5 ≤ 5*n) :
    (∑ i ∈ heavy g, deg g i) ≤ n + 4*(heavy g).card := by
  have base : (heavy g)ᶜ.card * 4 ≤ ∑ i ∈ (heavy g)ᶜ, deg g i := constant_lo fun i _ => high i
  have := split_total g (heavy g)
  have := compl_card (heavy g)
  omega

theorem sparse_high (h : High g) (s : total g + 5 ≤ 5*n)
    (q : 100*(missed (rev g)).card < n) : 80*(heavy g).card ≤ n := by
  have := count_heavy g h s
  have := hot_count g 10000
  omega

theorem weight (h : High g) (i : Fin n) :
    (if i ∈ (special g)ᶜ then 1 else 0) + 1 ≤
      (N g i ∩ heavy (rev g)).card + (if i ∈ missed g then 2 else 0) +
      (if i ∈ heavy g then 1 else 0) := by
  by_cases m : i ∈ missed g
  · rw [ite_eq_left m]
    split_ifs <;> omega
  have some : 1 ≤ (N g i ∩ heavy (rev g)).card := by
    have h' : ¬ ∀ j, g i j → deg (rev g) j ≤ 10000 := mt mem_missed.mpr m
    push Not at h'
    obtain ⟨j,ij,dj⟩ := h'
    exact card_pos.mpr ⟨j,mem_inter.mpr ⟨memN.mpr ij,mem_heavy.mpr (by omega)⟩⟩
  have hi := h i
  split_ifs <;> simp only [mem_compl,mem_special,mem_heavy] at * <;> omega

theorem special_many (h : Good g) (hd : High g) (hd' : High (rev g))
    (sm : total g + 5 ≤ 5*n) (hn : 1000000000000000000 ≤ n) :
    4*(special g)ᶜ.card < n := by
  have sm' : total (rev g)+5 ≤ 5*n := by rwa [total_rev]
  have q := few_missed h hd sm hn
  have q' := few_missed h.flip hd' sm' hn
  have p := sparse_high hd sm q'
  have p' := sparse_high hd' sm' q
  have mass : inc g univ (heavy (rev g)) ≤ n + 4*(heavy (rev g)).card := by
    rw [inc_swap,inc_all]
    exact mass_heavy _ hd' sm'
  have twice : (∑ i : Fin n, (if i ∈ missed g then (2:ℕ) else 0)) = (missed g).card*2 := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ missed g) = missed g by ext; simp]
    simp
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => weight hd i)
  have unit : (∑ _i : Fin n, (1:ℕ)) = n := by simp
  simp only [sum_add_distrib,unit_weight,twice,unit] at hs
  unfold inc at mass
  omega

theorem adjacent (h : Good g) (hd : High g) (hd' : High (rev g))
    (sm : total g + 5 ≤ 5*n) (hn : 1000000000000000000 ≤ n) :
    ∃ x ∈ special g, ∃ y ∈ special (rev g), g x y := by
  have px := special_many h hd hd' sm hn
  have py : 4*(special (rev g))ᶜ.card < n :=
    special_many h.flip hd' hd (by rwa [total_rev]) hn
  by_contra! avoid
  let T := (special (rev g))ᶜ \ heavy (rev g)
  have bound : (special g).card * 3 ≤ inc g (special g) T := by
    apply constant_lo
    intro i hi
    have := parts (N g i) (heavy (rev g))
    obtain ⟨a,b⟩ := mem_special.mp hi
    have sub : N g i ∩ (heavy (rev g))ᶜ ⊆ N g i ∩ T := by
      intro j hj
      obtain ⟨e,f⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨e,mem_sdiff.mpr ⟨mem_compl.mpr
        (fun k => avoid i hi j k (memN.mp e)),mem_compl.mp f⟩⟩
    apply le_trans _ (card_le_card sub)
    unfold deg at a
    omega
  rw [inc_swap] at bound
  have b : (∑ j ∈ T, deg (rev g) j) ≤ T.card * 4 := by
    apply constant_hi
    intro j hj
    exact le_of_not_gt (fun hi => (mem_sdiff.mp hj).2 (mem_heavy.mpr hi))
  have := (bound.trans (inc_le _ _ _)).trans b
  have := compl_card (special g)
  have sub : T.card ≤ (special (rev g))ᶜ.card := card_le_card sdiff_subset
  omega

#print axioms BipartiteSat.Five.special_many
#print axioms BipartiteSat.Five.adjacent
end
end BipartiteSat.Five
