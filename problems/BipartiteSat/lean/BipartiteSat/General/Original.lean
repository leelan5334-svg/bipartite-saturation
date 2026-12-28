import BipartiteSat
import BipartiteSat.General.Balanced

/-! Bridge to the prepared problem. Its definitions are used unchanged. -/
namespace BipartiteSat.General
open Finset
open scoped Classical
noncomputable section
variable {m n s t : ℕ}

theorem all_sizes (hs : 1 ≤ s) (ht : s ≤ t) (hm : m ≤ n) :
    minimum m n (fun g => ordinary g s t) (optimum m n (s-1) (t-1)) ∧
    minimum m n (fun g => semisat g s t) (optimum m n (s-1) (t-1)) := by
  have e := sharp (show s-1 ≤ t-1 by omega) hm
  rwa [show s-1+1=s by omega,show t-1+1=t by omega] at e

theorem conjecture (hs : 1 ≤ s) (ht : s ≤ t) (hn : t-1+(t-s)/2 ≤ n) :
    minimum n n (fun g => ordinary g s t) ((s+t-2)*n - (s+t-2)^2/4) ∧
    minimum n n (fun g => semisat g s t) ((s+t-2)*n - (s+t-2)^2/4) := by
  have e := balanced (show s-1 ≤ t-1 by omega) (n:=n) (by omega)
  rwa [show s-1+1=s by omega,show t-1+1=t by omega,show s-1+(t-1)=s+t-2 by omega] at e

def graph (E : Edges n) : Table n n := fun i j => (i,j) ∈ E

@[simp] theorem edges_graph (E : Edges n) : edges (graph E) = E := by
  ext ⟨i,j⟩
  simp [graph]

@[simp] theorem graph_edges (g : Table n n) : graph (edges g) = g := by
  funext i j
  exact propext mem_edges

theorem original_rows (g : Table n n) : Rows g t ↔ copy g 2 t := by
  constructor
  · rintro ⟨x,y,hxy,T,le,ok⟩
    obtain ⟨U,sub,eq⟩ := exists_subset_card_eq le
    refine ⟨{x,y},U,card_eq_two.mpr ⟨x,y,hxy,rfl⟩,eq,?_⟩
    intro i hi j hj
    have h := ok j (sub hj)
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact h.1
    · exact h.2
  · rintro ⟨S,T,hs,ht,ok⟩
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hs
    exact ⟨x,y,hxy,T,ht.ge,fun j hj =>
      ⟨ok x (by simp) j hj,ok y (by simp) j hj⟩⟩

theorem original_contains (E : Edges n) : Contains E t ↔ has (graph E) 2 t :=
  or_congr (original_rows _) (original_rows _)

theorem graph_insert (E : Edges n) (i j : Fin n) :
    graph (insert (i,j) E) = plus (graph E) i j := by
  funext x y
  simp [graph,plus,Prod.mk.injEq]

theorem original_saturation (E : Edges n) : Saturated E t ↔ ordinary (graph E) 2 t := by
  unfold Saturated ordinary
  simp only [original_contains]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro i j hn
    rw [← graph_insert]
    exact h (i,j) hn
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    rintro ⟨i,j⟩ hn
    rw [graph_insert]
    exact h i j hn

theorem original_minimum {z : ℕ} (h : minimum n n (fun g => ordinary g 2 t) z) :
    ExactAt n t z := by
  obtain ⟨⟨g,hg,eq⟩,lo⟩ := h
  refine ⟨⟨edges g,(original_saturation _).mpr (by rwa [graph_edges]),eq⟩,?_⟩
  intro E sat
  have e := lo (graph E) ((original_saturation E).mp sat)
  rwa [edges_graph] at e

theorem two_all (n : ℕ) (ht : 2 ≤ t) : ExactAt n t (optimum n n 1 (t-1)) :=
  original_minimum (all_sizes (by decide : 1 ≤ 2) ht (le_refl n)).1

theorem two_large (ht : 2 ≤ t) (hn : t-1+(t-2)/2 ≤ n) :
    ExactAt n t (t*n-t^2/4) := by
  have h := original_minimum (conjecture (by decide : 1 ≤ 2) ht hn).1
  rwa [show 2+t-2=t by omega] at h

theorem five (n : ℕ) : ExactAt n 5 (if n < 5 then n*n else 5*n-6) := by
  split_ifs with hn
  · have h := two_all n (by decide : 2 ≤ 5)
    change ExactAt n 5 (optimum n n 1 4) at h
    rcases lt_or_eq_of_le (show n ≤ 4 by omega) with lt|eq
    · rwa [balanced_tiny lt] at h
    · subst n
      exact h
  · exact two_large (by decide : 2 ≤ 5) (by omega)

theorem solved_family : FamilyTarget := by
  intro t ht
  exact ⟨t-1+(t-2)/2,fun _ hn => two_large (by omega) hn⟩

theorem solved_first : FirstTarget := solved_family 5 (by decide)

#print axioms BipartiteSat.General.all_sizes
#print axioms BipartiteSat.General.conjecture
#print axioms BipartiteSat.General.original_saturation
#print axioms BipartiteSat.General.two_all
#print axioms BipartiteSat.General.two_large
#print axioms BipartiteSat.General.five
#print axioms BipartiteSat.General.solved_family
#print axioms BipartiteSat.General.solved_first
end
end BipartiteSat.General
