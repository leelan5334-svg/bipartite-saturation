import BipartiteSat.General.Readout

/-! The local condition agrees with literal insertion of an edge.
An existing rectangle in the graph does not count as a new copy. -/
namespace BipartiteSat.General
open Finset
open scoped Classical
noncomputable section
variable {m n p r s t : ℕ} {g : Table m n} {x : Fin m} {y : Fin n}

def rectangle (g : Table m n) (S : Finset (Fin m)) (T : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j ∈ T, g i j

def copy (g : Table m n) (s t : ℕ) :=
  ∃ S T, S.card = s ∧ T.card = t ∧ rectangle g S T

def has (g : Table m n) (s t : ℕ) := copy g s t ∨ copy (tr g) s t

def plus (g : Table m n) (x : Fin m) (y : Fin n) : Table m n :=
  fun i j => (i=x ∧ j=y) ∨ g i j

def fresh (g : Table m n) (s t : ℕ) (x : Fin m) (y : Fin n) :=
  ∃ S T, S.card = s ∧ T.card = t ∧ x ∈ S ∧ y ∈ T ∧ rectangle (plus g x y) S T

def ordinary (g : Table m n) (s t : ℕ) :=
  ¬has g s t ∧ ∀ x y, ¬g x y → has (plus g x y) s t

def semisat (g : Table m n) (s t : ℕ) :=
  ∀ x y, ¬g x y → fresh g s t x y ∨ fresh (tr g) s t y x

theorem tr_plus (g : Table m n) (x : Fin m) (y : Fin n) :
    tr (plus g x y) = plus (tr g) y x := by
  funext i j
  simp [tr,plus,and_comm]

theorem fresh_copy (h : fresh g s t x y) : copy (plus g x y) s t := by
  obtain ⟨S,T,hs,ht,_,_,ok⟩ := h
  exact ⟨S,T,hs,ht,ok⟩

theorem copy_fresh (hc : ¬copy g s t) (h : copy (plus g x y) s t) :
    fresh g s t x y := by
  obtain ⟨S,T,hs,ht,ok⟩ := h
  have both : x ∈ S ∧ y ∈ T := by
    by_contra nh
    refine hc ⟨S,T,hs,ht,?_⟩
    intro i hi j hj
    rcases ok i hi j hj with ⟨rfl,rfl⟩ | old
    · exact (nh ⟨hi,hj⟩).elim
    · exact old
  exact ⟨S,T,hs,ht,both.1,both.2,ok⟩

theorem fresh_iff (hn : ¬g x y) :
    fresh g (p+1) (r+1) x y ↔ Face g p r x y := by
  constructor
  · rintro ⟨S,T,hs,ht,hx,hy,ok⟩
    refine ⟨S.erase x,by rw [card_erase_of_mem hx,hs,Nat.add_sub_cancel],
      notMem_erase _ _,?_,T.erase y,by rw [card_erase_of_mem hy,ht,Nat.add_sub_cancel],?_⟩
    · intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      exact (ok i hmem y hy).resolve_left fun z => hne z.1
    · intro j hj
      obtain ⟨hne,hmem⟩ := mem_erase.mp hj
      exact ⟨(ok x hx j hmem).resolve_left (fun z => hne z.2),fun i hi =>
        (ok i (mem_of_mem_erase hi) j hmem).resolve_left (fun z => hne z.2)⟩
  · rintro ⟨S,hs,hx,ys,T,ht,meet⟩
    have hy : y ∉ T := fun h => hn (meet y h).1
    refine ⟨insert x S,insert y T,by rw [card_insert_of_notMem hx,hs],
      by rw [card_insert_of_notMem hy,ht],mem_insert_self _ _,mem_insert_self _ _,?_⟩
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (meet _ hj).1
    · exact .inr (ys _ hi)
    · exact .inr ((meet _ hj).2 _ hi)

theorem semisat_iff : semisat g (p+1) (r+1) ↔ Strong g p r := by
  unfold semisat Strong
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun h =>
    or_congr (fresh_iff h) (fresh_iff (g:=tr g) (x:=j) (y:=i) h)

theorem ordinary_iff : ordinary g (p+1) (r+1) ↔ ¬has g (p+1) (r+1) ∧ Strong g p r := by
  rw [← semisat_iff]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro i j nh
    rcases h i j nh with l|r'
    · exact .inl (copy_fresh (fun ex => hc (.inl ex)) l)
    · rw [tr_plus] at r'
      exact .inr (copy_fresh (fun ex => hc (.inr ex)) r')
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro i j nh
    rcases h i j nh with l|r'
    · exact .inl (fresh_copy l)
    · exact .inr (by rw [tr_plus]; exact fresh_copy r')

theorem ordinary_implies (h : ordinary g s t) : semisat g s t := by
  intro i j nh
  rcases h.2 i j nh with l|r'
  · exact .inl (copy_fresh (fun ex => h.1 (.inl ex)) l)
  · rw [tr_plus] at r'
    exact .inr (copy_fresh (fun ex => h.1 (.inr ex)) r')

#print axioms BipartiteSat.General.semisat_iff
#print axioms BipartiteSat.General.ordinary_iff
end
end BipartiteSat.General
