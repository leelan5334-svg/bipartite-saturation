import BipartiteSat.Counts

/-! Exact charging when the outside columns all share four neighbours
with a single column of the pivot. Useful for both minimum-degree cases. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y z : Fin n}

theorem touches_outside {s : Finset (Fin n)} (hs : s.card ≤ deg g x)
    (hy : y ∈ s) (hne : ¬g x y) : ∃ j ∈ sᶜ, g x j := by
  by_contra! bad
  have sub : insert y (N g x) ⊆ s := by
    apply insert_subset hy
    intro j hj
    by_contra out
    exact bad j (mem_compl.mpr out) (memN.mp hj)
  have hh := card_le_card sub
  rw [card_insert_of_notMem (by simp [hne])] at hh
  unfold deg at hs
  omega

theorem one_anchor {s : Finset (Fin n)} (hy : y ∈ s)
    (hr : ∀ x, s.card ≤ deg g x) (hc : ∀ j, s.card ≤ deg (rev g) j)
    (he : ∀ j ∈ sᶜ, co (rev g) j y = 4) :
    n + (s.card-1)*s.card + sᶜ.card*4 ≤ total g := by
  let A := N (rev g) y
  have base : (s.card-1)*s.card ≤ ∑ i ∈ s.erase y, deg (rev g) i := by
    rw [← card_erase_of_mem hy]
    exact constant_lo (fun i _ => hc i)
  have hh := add_sum_erase s (deg (rev g)) hy
  have main : sᶜ.card * 4 ≤ inc (rev g) sᶜ A := by
    apply constant_lo
    intro j hj
    exact (he j hj).ge
  have more : Aᶜ.card ≤ inc g Aᶜ sᶜ := by
    apply outside_charge
    intro i hi
    have hn : ¬ g i y := by simpa [A] using hi
    exact touches_outside (hr i) hy hn
  rw [inc_swap g Aᶜ sᶜ] at more
  have split := inc_split (rev g) sᶜ A
  have sum := split_total (rev g) s
  rw [total_rev] at sum
  have size : deg (rev g) y + Aᶜ.card = n := compl_card A
  omega

theorem added_neighbour (cap : Cap g) {i j p u v : Fin n}
    (h : co g i p = 4) (incd : N g i ⊆ N g u)
    (hv : g p v) (hu : g u v) (ni : ¬ g i v) (np : ¬ g u j) (hp : g p j) : False := by
  have ne : u ≠ p := by intro e; subst p; contradiction
  have sub : insert v (N g i ∩ N g p) ⊆ N g u ∩ N g p := by
    apply insert_subset (mem_inter.mpr ⟨memN.mpr hu,memN.mpr hv⟩)
    intro k hk
    obtain ⟨a,b⟩ := mem_inter.mp hk
    exact mem_inter.mpr ⟨incd a,b⟩
  have hh := (card_le_card sub).trans (cap u p ne)
  rw [card_insert_of_notMem (by simp [ni])] at hh
  unfold co at h
  omega

/-- The surplus on one side pays for every vertex outside a neighbourhood. -/
theorem charge {u v : Fin n} (hd : High g) (uv : g u v)
    (hc : ∀ i, ¬g i v → co g i u = 4)
    (paid : (N g u)ᶜ.card ≤ inc g (N (rev g) v)ᶜ (N g u)ᶜ) :
    5*n ≤ total g + 4 := by
  let A := N (rev g) v
  have ha : u ∈ A := memN.mpr uv
  have h₁ : (A.card-1)*4 ≤ ∑ i ∈ A.erase u, deg g i := by
    rw [← card_erase_of_mem ha]
    exact constant_lo (fun i _ => hd i)
  have h₂ : Aᶜ.card*4 ≤ inc g Aᶜ (N g u) := by
    apply constant_lo
    intro i hi
    exact (hc i (by simpa [A] using hi)).ge
  have h₃ := inc_split g Aᶜ (N g u)
  have h₄ := split_total g A
  have h₅ := add_sum_erase A (deg g) ha
  have h₆ := compl_card A
  have h₇ : deg g u + (N g u)ᶜ.card = n := compl_card (N g u)
  have h₈ : 0 < A.card := card_pos.mpr ⟨_,ha⟩
  change (N g u)ᶜ.card ≤ inc g Aᶜ (N g u)ᶜ at paid
  omega

#print axioms BipartiteSat.Five.one_anchor
#print axioms BipartiteSat.Five.charge
end
end BipartiteSat.Five
