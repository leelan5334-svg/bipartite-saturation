import BipartiteSat.Basics

namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y z : Fin n}

def hot (g : R n) (k : ℕ) := univ.filter fun x => k < deg g x
def heavy (g : R n) := hot g 4
def mates (g : R n) (x : Fin n) := univ.filter fun z => z ≠ x ∧ co g x z = 4
def shared (g : R n) (u v : Fin n) := N g u ∩ N g v
def reach (g : R n) (k : ℕ) (x : Fin n) := if deg g x ≤ k then N g x else ∅

@[simp] theorem mem_hot {k : ℕ} : x ∈ hot g k ↔ k < deg g x := by simp [hot]
@[simp] theorem mem_heavy : x ∈ heavy g ↔ 4 < deg g x := by simp [heavy]
@[simp] theorem mem_mates : z ∈ mates g x ↔ z ≠ x ∧ co g x z = 4 := by simp [mates]
@[simp] theorem mem_shared {u v : Fin n} : z ∈ shared g u v ↔ g u z ∧ g v z := by simp [shared]

theorem reach_bound (g : R n) (k : ℕ) (x : Fin n) : (reach g k x).card ≤ k := by
  unfold reach
  split
  · exact ‹deg g x ≤ k›
  · simp

theorem reach_mem {k : ℕ} (h : deg g x ≤ k) (e : g x y) : y ∈ reach g k x := by
  rw [reach,ite_eq_left h]
  exact memN.mpr e

theorem hot_count (g : R n) (k : ℕ) : (hot g k).card*k ≤ total g := by
  calc
    _ ≤ ∑ i ∈ hot g k, deg g i := constant_lo fun _ h => (mem_hot.mp h).le
    _ ≤ total g := sum_mono _ (subset_univ _)

theorem two_members {s : Finset (Fin n)} (h : 2 ≤ s.card) : ∃ p ∈ s, ∃ q ∈ s, p ≠ q :=
  one_lt_card.mp h

theorem mate_pair (h : co g x z = 4) :
    ∃ a ∈ N g x, ∃ b ∈ N g x, a ≠ b ∧ g z a ∧ g z b := by
  obtain ⟨a,ha,b,hb,ab⟩ := two_members (s := N g x ∩ N g z) (by change 2 ≤ co g x z; omega)
  exact ⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,ab,
    memN.mp (mem_inter.mp ha).2,memN.mp (mem_inter.mp hb).2⟩

def collision (g : R n) (s : Finset (Fin n)) :=
  (s ×ˢ s).biUnion fun p => if p.1 = p.2 then ∅ else shared g p.1 p.2

theorem hit_collision {s : Finset (Fin n)} {a b v : Fin n}
    (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b) (av : g a v) (bv : g b v) :
    v ∈ collision g s := by
  refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  simpa [ab] using (show g a v ∧ g b v from ⟨av,bv⟩)

theorem collision_bound (bound : Cap g) (s : Finset (Fin n)) :
    (collision g s).card ≤ s.card*s.card*4 := by
  have hh : (collision g s).card ≤ (s ×ˢ s).card*4 := by
    unfold collision
    apply card_biUnion_le.trans
    apply constant_hi
    rintro ⟨a,b⟩ _
    by_cases e : a=b
    · simp [e]
    simpa [e,shared,co] using bound a b e
  rwa [card_product] at hh

theorem mate_count (bound : Cap (rev g)) (x : Fin n) :
    (mates g x).card ≤ deg g x*deg g x*4 := by
  apply le_trans _ (collision_bound bound (N g x))
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,b,hb,ab,av,bv⟩ := mate_pair (mem_mates.mp hz).2
  exact hit_collision ha hb ab av bv

theorem mate_bounded (bound : Cap (rev g)) {k : ℕ} (d : deg g x ≤ k) :
    (mates g x).card ≤ k*k*4 :=
  (mate_count bound x).trans (Nat.mul_le_mul_right 4 (Nat.mul_le_mul d d))

theorem small_family (bound : Cap (rev g)) {x : Fin n} (h : deg g x = 4) :
    (insert x (mates g x)).card ≤ 4 := by
  obtain ⟨a,ha,b,hb,ab⟩ := two_members (s := N g x) (by change 2 ≤ deg g x; omega)
  have sub : insert x (mates g x) ⊆ shared (rev g) a b := by
    intro v hv
    have nh : N g x ⊆ N g v := by
      rcases mem_insert.mp hv with e | hx
      · subst v; exact Subset.rfl
      · exact sub_of_eq h (mem_mates.mp hx).2
    exact mem_shared.mpr ⟨(memN (g := g)).mp (nh ha),(memN (g := g)).mp (nh hb)⟩
  exact (card_le_card sub).trans (bound a b ab)

theorem via3 (h : Good g) (x y : Fin n) :
    ∃ a ∈ N g x, ∃ b ∈ N (rev g) y, g b a := by
  by_cases e : g x y
  · exact ⟨y,memN.mpr e,x,memN.mpr e,e⟩
  rcases h.fill x y e with ⟨u,uy,hu⟩|⟨v,xv,hv⟩
  · obtain ⟨a,xa,ua⟩ := common_ne hu
    exact ⟨a,memN.mpr xa,u,memN.mpr uy,ua⟩
  · obtain ⟨b,by',bv⟩ := common_ne hv
    exact ⟨v,memN.mpr xv,b,memN.mpr by',bv⟩

theorem extra_budget (hd : High g) (s : Finset (Fin n)) :
    (∑ x ∈ s, deg g x) = 4*s.card + ∑ x ∈ s, (deg g x-4) := by
  rw [show 4*s.card = ∑ _ ∈ s, (4:ℕ) by simp [mul_comm],← sum_add_distrib]
  exact sum_congr rfl fun i _ => by have := hd i; omega

theorem one_le_sum {s : Finset (Fin n)} {f : Fin n → ℕ} {x : Fin n}
    (hx : x ∈ s) : f x ≤ ∑ i ∈ s, f i :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx

theorem outside_charge (s t : Finset (Fin n)) (g : R n)
    (h : ∀ x ∈ s, ∃ y ∈ t, g x y) : s.card ≤ inc g s t := by
  have : s.card * 1 ≤ inc g s t := by
    apply constant_lo
    intro x hx
    obtain ⟨v,hv,e⟩ := h x hx
    exact card_pos.mpr ⟨v,mem_inter.mpr ⟨memN.mpr e,hv⟩⟩
  simpa using this

theorem restrict_sum {s t : Finset (Fin n)} (g : R n)
    (h : ∀ x ∈ s, N g x ⊆ t) : inc g s t = ∑ x ∈ s, deg g x := by
  exact sum_congr rfl fun x hx => congrArg card (inter_eq_left.mpr (h x hx))

end
end BipartiteSat.Five
