import BipartiteSat.Basics

/-! The original "insert any nonedge" definition exactly matches the local criterion. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev graph (E : Edges n) : R n := fun i j => (i,j) ∈ E
def pairs (g : R n) : Edges n := univ.filter fun e => g e.1 e.2
@[simp] theorem mem_pairs {g : R n} {i j : Fin n} : (i,j) ∈ pairs g ↔ g i j := by
  simp [pairs]
@[simp] theorem graph_pairs (g : R n) : graph (pairs g) = g := by
  funext i j
  exact propext mem_pairs
@[simp] theorem pairs_graph (E : Edges n) : pairs (graph E) = E := by
  ext ⟨x,y⟩
  simp [graph]

theorem pairs_total (g : R n) : (pairs g).card = total g := by
  let f := fun i : Fin n => (N g i).image (fun j => (i,j))
  have eq : pairs g = univ.biUnion f := by
    ext ⟨i,j⟩
    simp [f]
  rw [eq,card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ fun _ _ e => congrArg Prod.snd e
  · intro i _ k _ h
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ hi hk
    simp [f] at hi hk
    grind

theorem total_graph (E : Edges n) : total (graph E) = E.card := by
  rw [← pairs_total,pairs_graph]

theorem rows_cap (g : R n) : ¬Rows g 5 ↔ Cap g := by
  have eq (i k : Fin n) : common g i k = N g i ∩ N g k := by
    ext y
    simp [common]
  simp only [rows_iff,eq,Cap,co,not_exists,not_and]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => by omega

def add (g : R n) (x y : Fin n) : R n := fun i j => (i=x ∧ j=y) ∨ g i j

theorem insert_graph (E : Edges n) (x y : Fin n) :
    graph (insert (x,y) E) = add (graph E) x y := by
  funext i j
  simp [graph,add,Prod.mk.injEq]

theorem rev_add (g : R n) (x y : Fin n) : rev (add g x y) = add (rev g) y x := by
  funext i j
  simp [add,and_comm]

theorem step_iff {g : R n} (hc : Cap g) {x y : Fin n} (hn : ¬g x y) :
    Rows (add g x y) 5 ↔ Hit g x y := by
  have unchanged (v : Fin n) (hv : v ≠ x) : N (add g x y) v = N g v := by
    ext j
    simp [add,hv]
  have changed : N (add g x y) x = insert y (N g x) := by
    ext j
    simp [add]
  have comp (v : Fin n) (hv : v ≠ x) :
      (5 ≤ co (add g x y) x v ↔ g v y ∧ co g x v = 4) := by
    have hh := hc x v hv.symm
    rw [co,changed,unchanged v hv]
    by_cases a : g v y
    · rw [insert_inter_of_mem (memN.mpr a),card_insert_of_notMem (by simp [hn])]
      simp only [a,true_and]
      unfold co at *
      omega
    · rw [insert_inter_of_notMem (by simpa using a)]
      simp only [a,false_and,iff_false]
      unfold co at *
      omega
  have alt : Rows (add g x y) 5 ↔ ∃ u v, u ≠ v ∧ 5 ≤ co (add g x y) u v := by
    rw [rows_iff]
    have e (u v : Fin n) : common (add g x y) u v = N (add g x y) u ∩ N (add g x y) v := by
      ext j
      simp [common]
    simp only [e,co]
  rw [alt]
  constructor
  · rintro ⟨u,v,huv,high⟩
    by_cases a : u = x
    · subst u
      exact ⟨v,(comp v huv.symm).mp high⟩
    by_cases b : v = x
    · subst v
      rw [co_comm] at high
      exact ⟨u,(comp u huv).mp high⟩
    · rw [co,unchanged u a,unchanged v b] at high
      exact (Nat.not_succ_le_self 4 (high.trans (hc u v huv))).elim
  · rintro ⟨v,a,b⟩
    have hv : v ≠ x := by intro e; subst v; contradiction
    exact ⟨x,v,hv.symm,(comp v hv).mpr ⟨a,b⟩⟩

theorem criterion (E : Edges n) : Saturated E 5 ↔ Good (graph E) := by
  have clean : ¬Contains E 5 ↔ Cap (graph E) ∧ Cap (rev (graph E)) := by
    rw [← rows_cap,← rows_cap]
    exact not_or
  have plus (a : Cap (graph E)) (b : Cap (rev (graph E))) (i j : Fin n) (h : (i,j) ∉ E) :
      Contains (insert (i,j) E) 5 ↔ Hit (graph E) i j ∨ Hit (rev (graph E)) j i := by
    change Rows (graph (insert (i,j) E)) 5 ∨ Rows (rev (graph (insert (i,j) E))) 5 ↔ _
    rw [insert_graph,rev_add,step_iff a h,step_iff b (show ¬rev (graph E) j i from h)]
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨a,b⟩ := clean.mp hc
    exact ⟨a,b,fun i j hn => (plus a b i j hn).mp (h (i,j) hn)⟩
  · intro h
    refine ⟨clean.mpr ⟨h.left,h.right⟩,?_⟩
    rintro ⟨i,j⟩ hn
    exact (plus h.left h.right i j hn).mpr (h.fill i j hn)

#print axioms BipartiteSat.Five.total_graph
#print axioms BipartiteSat.Five.criterion
end
end BipartiteSat.Five
