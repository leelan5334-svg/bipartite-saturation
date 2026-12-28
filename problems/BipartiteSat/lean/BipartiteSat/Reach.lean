import BipartiteSat.Counts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Three-step paths and surplus bounds. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y z : Fin n}

def missed (g : R n) : Finset (Fin n) :=
  univ.filter fun x => ∀ z, g x z → deg (rev g) z ≤ 10000

@[simp] theorem mem_missed :
    x ∈ missed g ↔ ∀ z, g x z → deg (rev g) z ≤ 10000 := by simp [missed]

theorem shadow (h : Good g) (y : Fin n) :
    (missed g).card ≤ (∑ w ∈ N (rev g) y, deg g w)*10000 := by
  let A := fun w => (N g w).biUnion (reach (rev g) 10000)
  have sub (p) (hp : p ∈ missed g) : ∃ w ∈ N (rev g) y, p ∈ A w := by
    obtain ⟨a,ha,b,hb,ba⟩ := via3 h p y
    have last := mem_missed.mp hp a (memN.mp ha)
    exact ⟨b,hb,mem_biUnion.mpr ⟨a,memN.mpr ba,reach_mem last ((memN (g := g)).mp ha)⟩⟩
  have bound (w) : (A w).card ≤ deg g w * 10000 :=
    card_biUnion_le.trans (constant_hi fun _ _ => reach_bound _ _ _)
  rw [sum_mul]
  exact (cover sub).trans (sum_le_sum fun w _ => bound w)

theorem opposite_small (h : Good g) (hx : x ∈ missed g) (dx : deg g x ≤ 10000) :
    (missed (rev g)).card ≤ 1000000000000 := by
  have bound : (∑ w ∈ N g x, deg (rev g) w) ≤ (N g x).card*10000 :=
    constant_hi fun v hv => mem_missed.mp hx v (memN.mp hv)
  change (∑ w ∈ N g x, deg (rev g) w) ≤ deg g x*10000 at bound
  have hq : (missed (rev g)).card ≤ (∑ w ∈ N g x, deg (rev g) w)*10000 := shadow h.flip x
  omega

theorem count_heavy (g : R n) (h : High g) (s : total g + 5 ≤ 5*n) :
    (heavy g).card ≤ (missed (rev g)).card + 5*(hot g 10000).card := by
  let U := hot g 10000
  let B := heavy g
  have touch : (missed (rev g))ᶜ.card ≤ ∑ x ∈ U, deg g x := by
    change (missed (rev g))ᶜ.card ≤ ∑ x ∈ U, (N g x).card
    apply cover (A := N g)
    intro j hj
    have hh : ¬∀ i, g i j → deg g i ≤ 10000 := by simpa using hj
    push Not at hh
    obtain ⟨i,hi,large⟩ := hh
    exact ⟨i,mem_hot.mpr large,memN.mpr hi⟩
  have rest : 4*Uᶜ.card + (B \ U).card ≤ ∑ i ∈ Uᶜ, deg g i := by
    have part : Uᶜ.filter (fun i => i ∈ B) = B \ U := by ext; simp [and_comm]
    have eq : (B \ U).card = ∑ i ∈ Uᶜ, if i ∈ B then (1:ℕ) else 0 := by
      rw [← sum_filter,part]
      simp
    rw [show 4*Uᶜ.card = ∑ _ ∈ Uᶜ, (4:ℕ) by simp [mul_comm],eq,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have := h i
    by_cases e : i ∈ B
    · simp only [e,↓reduceIte]
      exact mem_heavy.mp e
    · simp [e,this]
  have hb : B.card ≤ (B \ U).card + U.card := by
    apply card_or
    intro i hi
    by_cases hu : i ∈ U
    · exact .inr hu
    · exact .inl (mem_sdiff.mpr ⟨hi,hu⟩)
  have q := compl_card (missed (rev g))
  have d := split_total g U
  have u := compl_card U
  change B.card ≤ (missed (rev g)).card + 5*U.card
  omega

/-- An uncovered side of size n/100 yields a degree-four vertex avoiding
all opposite degrees above 10000. -/
theorem pick_four (h : Good g) (hm : High g) (s : total g + 5 ≤ 5*n)
    (hn : 1000000000000000000 ≤ n) (big : n ≤ 100*(missed g).card) :
    ∃ x ∈ missed g, deg g x = 4 := by
  have hc := hot_count g 10000
  obtain ⟨v,hv,low⟩ : ∃ v ∈ missed g, deg g v ≤ 10000 := by
    by_contra! no
    have sub : missed g ⊆ hot g 10000 := fun x hx => mem_hot.mpr (no x hx)
    have := card_le_card sub
    omega
  have hq := opposite_small h hv low
  have hw := count_heavy g hm s
  by_contra! bad
  have sub : missed g ⊆ heavy g := by
    intro w h₁
    have := bad w h₁
    have := hm w
    exact mem_heavy.mpr (by omega)
  have := card_le_card sub
  omega

def outside (g : R n) (x : Fin n) :=
  (N g x ∪ (mates g x).biUnion (N g))ᶜ

theorem disjoint_out (hy : y ∈ outside g x) : N (rev g) y ⊆ (mates g x)ᶜ := by
  intro w hw
  apply mem_compl.mpr
  intro m
  exact mem_compl.mp hy (mem_union_right _ (mem_biUnion.mpr ⟨w,m,by simpa using hw⟩))

theorem outside_bound (h : Good g) (hx : x ∈ missed g) (dx : deg g x = 4) :
    (outside g x).card ≤ 1600000000 := by
  have hh : (outside g x).card ≤ (N g x).card * (10000*10000*4) := by
    apply cover_const (A := mates (rev g))
    · intro v hv
      have hn : ¬g x v := fun e => mem_compl.mp hv (mem_union_left _ (memN.mpr e))
      rcases h.fill x v hn with ⟨p,hp,eq⟩|⟨j,hj,eq⟩
      · have ne : p ≠ x := by intro e; subst p; contradiction
        exact (mem_compl.mp hv (mem_union_right _ (mem_biUnion.mpr
          ⟨p,mem_mates.mpr ⟨ne,eq⟩,memN.mpr hp⟩))).elim
      · have ne : v ≠ j := by intro e; subst v; exact hn hj
        exact ⟨j,memN.mpr hj,mem_mates.mpr ⟨ne,(co_comm _ _ _).trans eq⟩⟩
    · intro z hz
      exact mate_bounded h.left (mem_missed.mp hx z (memN.mp hz))
  unfold deg at dx
  omega

theorem outside_surplus (hm : High g) (s : total g + 5 ≤ 5*n) (dx : deg g x = 4) :
    (∑ w ∈ (mates g x)ᶜ, (deg g w-4)) + 1 ≤ (outside g x).card := by
  let U := N g x ∪ (mates g x).biUnion (N g)
  have cover1 : (U \ N g x).card ≤ ∑ z ∈ mates g x, (N g z \ N g x).card := by
    apply cover (A := fun z => N g z \ N g x)
    intro j hj
    obtain ⟨hU,hj⟩ := mem_sdiff.mp hj
    obtain ⟨z,hz,he⟩ := mem_biUnion.mp ((mem_union.mp hU).resolve_left hj)
    exact ⟨z,hz,mem_sdiff.mpr ⟨he,hj⟩⟩
  have size : U.card ≤ (U \ N g x).card + (N g x).card := by
    apply card_or
    intro i hi
    by_cases hit : i ∈ N g x
    · exact .inr hit
    · exact .inl (mem_sdiff.mpr ⟨hi,hit⟩)
  have eq : (∑ z ∈ mates g x, (N g z \ N g x).card) =
      ∑ z ∈ mates g x, (deg g z-4) := by
    apply sum_congr rfl
    intro z hz
    have hz' := (mem_mates.mp hz).2
    rw [co_comm] at hz'
    have e := card_inter_add_card_sdiff (N g z) (N g x)
    unfold co at hz'
    unfold deg
    omega
  have base := split_total g (mates g x)
  rw [extra_budget hm,extra_budget hm] at base
  have := compl_card (mates g x)
  have := compl_card U
  unfold deg at dx
  change _ ≤ Uᶜ.card
  omega

#print axioms BipartiteSat.Five.pick_four
#print axioms BipartiteSat.Five.outside_surplus
end
end BipartiteSat.Five
