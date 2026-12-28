import BipartiteSat.Hub

/-! The hub misses a pivot neighbour. It sees every outside column, and
the missed column forces a degree at least five elsewhere in the core. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y i j k u v w : Fin n}

theorem full_outside (p : Pivot g x) (hu : Hub g x u) (xk : g x k) (uk : ¬g u k) :
    ∀ y ∈ (N g x)ᶜ, g u y := by
  obtain ⟨_,_,_,zero,through,twos⟩ := missing_shape p hu xk uk
  intro y hy
  have r := regular_of_zero p zero hy
  obtain ⟨i,hi,c⟩ := outside_column p hy
  obtain ⟨t,_,tagi⟩ := witness_label p hy hi c
  obtain ⟨j,v,tag,ji⟩ := alternative p hi
  obtain ⟨w,hw,wy,wi,wj,_⟩ := force_multi p r hi c tag ji
  by_cases e : w=u
  · exact e ▸ wy
  have wk := through w hw e
  have ik : i ≠ k := by intro eq; subst i; exact uk (hu.sees t _ tagi)
  have jk : j ≠ k := by intro eq; subst j; exact uk (hu.sees v _ tag)
  have := triple_seen (memN.mp hi) tag.pivot xk wi wj wk ji.symm ik jk
  have := twos w hw
  omega

theorem pivot_row_mass (p : Pivot g x) (hu : Hub g x u) (xk : g x k) (uk : ¬g u k) :
    n ≤ deg g u + 1 := by
  obtain ⟨_,_,_,_,_,twos⟩ := missing_shape p hu xk uk
  have a := twos u hu.multirow
  have sub : (N g x)ᶜ ⊆ N g u ∩ (N g x)ᶜ :=
    fun y hy => mem_inter.mpr ⟨memN.mpr (full_outside p hu xk uk y hy),hy⟩
  have b := card_le_card sub
  have c := parts (N g u) (N g x)
  have d : (N g x).card = 3 := three p
  have := compl_card (N g x)
  unfold deg
  unfold cnt at a
  omega

theorem force_at_k (p : Pivot g x) (hu : Hub g x u) (xk : g x k) (uk : ¬g u k)
    (tag : Tag g x v i) :
    4 ≤ deg g v ∧ ∃ w ∈ (core g x).erase u, 5 ≤ deg g w := by
  have ik : k ≠ i := by intro e; subst i; exact uk (hu.sees _ _ tag)
  have miss : ¬g v k := fun e => ik (tag.unique xk e)
  have d := (missing_shape p hu xk uk).2.1
  have hit := first_height p.good.flip (show ¬rev g k v from miss) (by omega)
  obtain ⟨w,wk,eq⟩ := hit
  change co g v w = 4 at eq
  change g w k at wk
  obtain ⟨mw,_⟩ := small_pair p tag xk ik wk eq
  have wu : w ≠ u := by intro e; subst w; contradiction
  exact ⟨eq.ge.trans (co_le _ _ _),w,mem_erase.mpr ⟨wu,mem_core.mpr (.inr mw)⟩,
    co_large eq wk miss⟩

theorem missing_impossible (p : Pivot g x) (hu : Hub g x u)
    (xk : g x k) (uk : ¬g u k) : False := by
  let T := core g x
  obtain ⟨m,_,zero,_,_,_⟩ := missing_shape p hu xk uk
  have tc : T.card = 4 := by simp [T,m]
  have ut : u ∈ T := mem_core.mpr (.inr hu.multirow)
  have ub := pivot_row_mass p hu xk uk
  have outer : Tᶜ.card*4 ≤ ∑ v ∈ Tᶜ, deg g v := by
    apply constant_lo
    intro v hv
    obtain ⟨i,hv'⟩ := tag_or_zero (mem_compl.mp hv) zero
    exact (force_at_k p hu xk uk hv').1
  obtain ⟨i,v,tag,_⟩ := alternative p (memN.mpr xk)
  obtain ⟨w,hw,high⟩ := (force_at_k p hu xk uk tag).2
  have low : ((T.erase u).erase w).card*3 ≤ ∑ t ∈ (T.erase u).erase w, deg g t :=
    constant_lo fun t _ => (three p).ge.trans (p.least t)
  rw [card_erase_of_mem hw,card_erase_of_mem ut,tc] at low
  have split := split_total g T
  rw [← add_sum_erase T _ ut,← add_sum_erase (T.erase u) _ hw] at split
  have := compl_card T
  have := p.few
  omega

#print axioms BipartiteSat.Five.missing_impossible
end
end BipartiteSat.Five
