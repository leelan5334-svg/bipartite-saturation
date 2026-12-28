import BipartiteSat.General.Closed
import BipartiteSat.General.Original

/-! Semantic cross-check using a stand-alone question about finite sets of edges. -/
namespace UnorderedBiclique
open Finset
open scoped Classical
noncomputable section
namespace Review
open BipartiteSat.General
variable {m n s t z : ℕ} {x : Fin m} {y : Fin n} {E : Graph m n}

def view (E : Graph m n) : Table m n := fun i j => (i,j) ∈ E

@[simp] theorem view_edges (g : Table m n) : view (edges g) = g := by
  funext i j
  exact propext mem_edges

@[simp] theorem edges_view (E : Graph m n) : edges (view E) = E := by
  ext ⟨i,j⟩
  simp [view]

theorem rectangle_iff {S : Finset (Fin m)} {T : Finset (Fin n)} :
    S ×ˢ T ⊆ E ↔ rectangle (view E) S T := by
  constructor
  · exact fun h i hi j hj => h (mem_product.mpr ⟨hi,hj⟩)
  · rintro h ⟨i,j⟩ hij
    exact h i (mem_product.mp hij).1 j (mem_product.mp hij).2

theorem reverse {S : Finset (Fin m)} {T : Finset (Fin n)} {g : Table m n} :
    rectangle g S T ↔ rectangle (tr g) T S :=
  ⟨fun h j hj i hi => h i hi j hj,fun h i hi j hj => h j hj i hi⟩

theorem insert_view (E : Graph m n) (i : Fin m) (j : Fin n) :
    view (insert (i,j) E) = plus (view E) i j := by
  funext u v
  simp [view,plus,Prod.mk.injEq]

theorem free_iff : free s t E ↔ ¬has (view E) s t := by
  constructor
  · rintro h (⟨S,T,a,b,ok⟩|⟨T,S,b,a,ok⟩)
    · exact h S T (.inl ⟨a,b⟩) (rectangle_iff.mpr ok)
    · exact h S T (.inr ⟨a,b⟩) (rectangle_iff.mpr (reverse.mpr ok))
  · intro h S T allowed hi
    rcases allowed with ⟨a,b⟩|⟨a,b⟩
    · exact h (.inl ⟨S,T,a,b,rectangle_iff.mp hi⟩)
    · exact h (.inr ⟨T,S,b,a,reverse.mp (rectangle_iff.mp hi)⟩)

theorem ordinary_view : UnorderedBiclique.ordinary s t E ↔
    BipartiteSat.General.ordinary (view E) s t := by
  unfold UnorderedBiclique.ordinary BipartiteSat.General.ordinary
  simp only [free_iff,not_not]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro i j hn
    rw [← insert_view]
    exact h (i,j) hn
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    rintro ⟨i,j⟩ hn
    rw [insert_view]
    exact h i j hn

theorem new_rectangle {S : Finset (Fin m)} {T : Finset (Fin n)} (hn : (x,y) ∉ E) :
    (S ×ˢ T ⊆ insert (x,y) E ∧ ¬S ×ˢ T ⊆ E) ↔
    x ∈ S ∧ y ∈ T ∧ rectangle (plus (view E) x y) S T := by
  rw [← insert_view,← rectangle_iff]
  constructor
  · rintro ⟨sub,old⟩
    have he : (x,y) ∈ S ×ˢ T := by
      by_contra bad
      refine old fun e h => (mem_insert.mp (sub h)).resolve_left ?_
      rintro rfl
      contradiction
    exact ⟨(mem_product.mp he).1,(mem_product.mp he).2,sub⟩
  · rintro ⟨hx,hy,sub⟩
    exact ⟨sub,fun old => hn (old (mem_product.mpr ⟨hx,hy⟩))⟩

theorem strong_view : strong s t E ↔ semisat (view E) s t := by
  constructor
  · intro h i j hn
    obtain ⟨S,T,allowed,ok⟩ := h (i,j) hn
    obtain ⟨hi,hj,rect⟩ := (new_rectangle (E:=E) (x:=i) (y:=j) hn).mp ok
    rcases allowed with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨S,T,a,b,hi,hj,rect⟩
    · exact .inr ⟨T,S,b,a,hj,hi,by rw [← tr_plus]; exact reverse.mp rect⟩
  · rintro h ⟨i,j⟩ hn
    rcases h i j hn with ⟨S,T,a,b,hi,hj,rect⟩|⟨T,S,b,a,hj,hi,rect⟩
    · exact ⟨S,T,.inl ⟨a,b⟩,(new_rectangle hn).mpr ⟨hi,hj,rect⟩⟩
    · rw [← tr_plus] at rect
      exact ⟨S,T,.inr ⟨a,b⟩,(new_rectangle hn).mpr ⟨hi,hj,reverse.mpr rect⟩⟩

theorem bridge {P : Graph m n → Prop} {Q : Table m n → Prop}
    (equiv : ∀ E, P E ↔ Q (view E)) (h : minimum m n Q z) : exactMinimum m n P z := by
  obtain ⟨⟨g,hg,he⟩,lo⟩ := h
  refine ⟨⟨edges g,(equiv _).mpr (by rwa [view_edges]),he⟩,?_⟩
  intro E good
  have q := lo _ ((equiv E).mp good)
  rwa [edges_view] at q

end Review
open Review

theorem solved : Claim := by
  intro m n s t hm hs ht
  rw [← BipartiteSat.General.closed hs ht hm]
  obtain ⟨a,b⟩ := BipartiteSat.General.all_sizes hs ht hm
  exact ⟨bridge (fun _ => ordinary_view) a,bridge (fun _ => strong_view) b⟩

#print axioms UnorderedBiclique.Review.ordinary_view
#print axioms UnorderedBiclique.Review.strong_view
#print axioms UnorderedBiclique.solved
end
end UnorderedBiclique
