import BipartiteSat.General.Partition

/-! The extremal graph for two sufficiently large classes. -/
namespace BipartiteSat.General
open Finset
open scoped Classical
noncomputable section
variable {m n p r k d : ℕ}
variable (L : Side m p d) (R : Side n p d) (c : Table d d)

def mix : Table m n := fun i j =>
  i ∈ L.hubs ∨ j ∈ R.hubs ∨ (i ∈ L.rest ∧ j ∈ R.rest) ∨
    ∃ a b, L.emb a = i ∧ R.emb b = j ∧ c a b

theorem tr_mix : tr (mix L R c) = mix R L (tr c) := by
  funext i j
  unfold tr mix
  apply propext
  constructor
  · rintro (h|h|⟨h,k⟩|⟨a,b,u,v,w⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl ⟨k,h⟩))
    · exact .inr (.inr (.inr ⟨b,a,v,u,w⟩))
  · rintro (h|h|⟨h,k⟩|⟨a,b,u,v,w⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl ⟨k,h⟩))
    · exact .inr (.inr (.inr ⟨b,a,v,u,w⟩))

theorem deg_hub (i : Fin m) (hi : i ∈ L.hubs) : deg (mix L R c) i = n := by
  have e : nbr (mix L R c) i = univ := by ext j; simp [mix,hi]
  rw [deg,e,card_univ,Fintype.card_fin]

theorem deg_rest (i : Fin m) (hi : i ∈ L.rest) : deg (mix L R c) i = n-d := by
  obtain ⟨nh,nb⟩ := L.in_rest.mp hi
  have e : nbr (mix L R c) i = R.hubs ∪ R.rest := by
    ext j
    rw [mem_nbr,mem_union]
    constructor
    · rintro (h|h|h|⟨a,b,u,_,_⟩)
      · contradiction
      · exact .inl h
      · exact .inr h.2
      · exact (nb (L.in_body.mpr ⟨a,u⟩)).elim
    · exact fun h => h.elim (fun t => .inr (.inl t)) (fun t => .inr (.inr (.inl ⟨hi,t⟩)))
  rw [deg,e,card_union_of_disjoint R.split_rest,R.size,R.rest_size]
  have := R.size_le
  omega

theorem deg_body (h : ∀ a, deg c a = k) (i : Fin m) (hi : i ∈ L.body) :
    deg (mix L R c) i = p+k := by
  obtain ⟨a,rfl⟩ := L.in_body.mp hi
  have e : nbr (mix L R c) (L.emb a) = R.hubs ∪ (nbr c a).map R.emb := by
    ext j
    rw [mem_nbr,mem_union,mem_map]
    constructor
    · rintro (h₁|h₂|h₃|⟨a',b,u,v,w⟩)
      · exact (L.not_hub a h₁).elim
      · exact .inl h₂
      · exact ((L.in_rest.mp h₃.1).2 hi).elim
      · have := L.emb.injective u
        subst a'
        exact .inr ⟨b,mem_nbr.mpr w,v⟩
    · rintro (h₂|⟨b,hb,hj⟩)
      · exact .inr (.inl h₂)
      · exact .inr (.inr (.inr ⟨a,b,rfl,hj,mem_nbr.mp hb⟩))
  have dis : Disjoint R.hubs ((nbr c a).map R.emb) := by
    apply disjoint_left.mpr
    intro j hj he
    obtain ⟨b,_,rfl⟩ := mem_map.mp he
    exact R.not_hub b hj
  rw [deg,e,card_union_of_disjoint dis,R.size,card_map]
  exact congrArg (p + ·) (h a)

theorem no_mix (hp : p ≤ r) (h : ∀ a, deg c a=r-p)
    (room : d = m-p ∨ n-r ≤ d) : ¬copy (mix L R c) (p+1) (r+1) := by
  refine no_copy L.hubs L.size.le ?_
  intro i hi
  rcases L.three i with hh|hb|he
  · contradiction
  · rw [deg_body L R c h i hb]; omega
  · rw [deg_rest L R c i he]
    have := card_pos.mpr (show L.rest.Nonempty from ⟨i,he⟩)
    rw [L.rest_size] at this
    omega

theorem full_mix (hp : p ≤ r) (h : ∀ a, deg c a=r-p)
    {i : Fin m} {j : Fin n} (hb : i ∈ L.body) (hn : ¬mix L R c i j) :
    Face (mix L R c) p r i j :=
  full_face L.hubs L.size (fun _ hi _ => .inl hi)
    ((deg_body L R c h i hb).trans (by omega)) hn

theorem mix_ordinary (hp : p ≤ r) (hm : m ≤ n) (h : Regular c (r-p))
    (room : d = m-p ∨ n-r ≤ d) : ordinary (mix L R c) (p+1) (r+1) := by
  rw [ordinary_iff]
  constructor
  · refine not_or.mpr ⟨no_mix L R c hp h.1 room,?_⟩
    rw [tr_mix]
    exact no_mix R L (tr c) hp h.2 (.inr (by omega))
  · intro i j hn
    by_cases h₁ : i ∈ L.body
    · exact .inl (full_mix L R c hp h.1 h₁ hn)
    have h₂ : j ∈ R.body := by
      by_contra he
      have a := L.in_rest.mpr ⟨fun t => hn (.inl t),h₁⟩
      have b := R.in_rest.mpr ⟨fun t => hn (.inr (.inl t)),he⟩
      exact hn (.inr (.inr (.inl ⟨a,b⟩)))
    right
    rw [tr_mix]
    exact full_mix R L (tr c) hp h.2 h₂ (by rw [← tr_mix]; exact hn)

theorem mix_size (hp : p ≤ r) (h : Regular c (r-p)) :
    (edges (mix L R c)).card = p*n+d*r+(m-p-d)*(n-d) := by
  rw [edge_count]
  refine L.total _ (deg_hub L R c) ?_ (deg_rest L R c)
  intro i hi
  rw [deg_body L R c h.1 i hi]
  omega

#print axioms BipartiteSat.General.mix_ordinary
#print axioms BipartiteSat.General.mix_size
end
end BipartiteSat.General
