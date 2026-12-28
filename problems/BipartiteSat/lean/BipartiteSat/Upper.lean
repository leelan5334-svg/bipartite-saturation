import BipartiteSat.Bridge

/-! The conventional construction with a universal pair, a singleton
block and a cubic block (the diagonal and the two directions of a cycle). -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def model (n : ℕ) : R n := fun x y =>
  x.val = 0 ∨ y.val = 0 ∨ x = y ∨
    (2 ≤ x.val ∧ 2 ≤ y.val ∧
      (x.val+1 = y.val ∨ y.val+1 = x.val ∨
       (x.val = 2 ∧ y.val+1 = n) ∨ (y.val = 2 ∧ x.val+1 = n)))

theorem symmetric (n : ℕ) : rev (model n) = model n := by
  funext x y
  apply propext
  change model n y x ↔ model n x y
  unfold model
  omega

theorem model_zero (h : 5 ≤ n) : N (model n) ⟨0,by omega⟩ = univ := by
  ext y
  simp [model]

theorem model_one (h : 5 ≤ n) : N (model n) ⟨1,by omega⟩ = {⟨0,by omega⟩,⟨1,by omega⟩} := by
  ext y
  rw [memN,mem_insert,mem_singleton]
  simp only [model,Fin.ext_iff]
  omega

theorem four_card {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
  simp [card_insert_of_notMem,ab,ac,ad,bc,bd,cd]

theorem model_degree (h : 5 ≤ n) (x : Fin n) (hx : 2 ≤ x.val) :
    deg (model n) x = 4 := by
  let a : Fin n := ⟨0,by omega⟩
  let p : Fin n := ⟨if x.val=2 then n-1 else x.val-1,by split <;> omega⟩
  let q : Fin n := ⟨if x.val+1=n then 2 else x.val+1,by split <;> omega⟩
  have e : N (model n) x = {a,x,p,q} := by
    ext y
    simp only [memN,model,mem_insert,mem_singleton,Fin.ext_iff,a,p,q]
    split_ifs <;> omega
  rw [deg,e]
  have ha : a.val = 0 := rfl
  have hp : p.val ≥ 2 ∧ p.val ≠ x.val := by
    dsimp [p]
    split <;> omega
  have hq : q.val ≥ 2 ∧ q.val ≠ x.val := by
    dsimp [q]
    split <;> omega
  have hpq : p.val ≠ q.val := by
    dsimp [p,q]
    split_ifs <;> omega
  exact four_card (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem model_small (h : 5 ≤ n) (x : Fin n) (hx : x.val ≠ 0) :
    deg (model n) x ≤ 4 := by
  by_cases e : x.val = 1
  · have hx' : x = ⟨1,by omega⟩ := Fin.ext e
    rw [hx',deg,model_one h]
    exact (card_insert_le _ _).trans (by simp)
  exact (model_degree h x (by omega)).le

theorem model_cap (h : 5 ≤ n) : Cap (model n) := by
  intro x z xz
  by_cases h₀ : x.val = 0
  · rw [co_comm]
    exact (co_le _ _ _).trans (model_small h z (by omega))
  exact (co_le _ _ _).trans (model_small h x h₀)

theorem model_hit (h : 5 ≤ n) (x y : Fin n) (hx : 2 ≤ x.val) :
    Hit (model n) x y := by
  refine ⟨⟨0,by omega⟩,Or.inl rfl,?_⟩
  rw [co,model_zero h,inter_univ]
  exact model_degree h x hx

theorem model_good (h : 5 ≤ n) : Good (model n) := by
  refine ⟨model_cap h,by rw [symmetric]; exact model_cap h,?_⟩
  intro x y hxy
  rw [symmetric]
  unfold model at hxy
  by_cases a : 2 ≤ x.val
  · exact Or.inl (model_hit h _ _ a)
  · exact Or.inr (model_hit h _ _ (by omega))

theorem model_total (h : 5 ≤ n) : total (model n) = 5*n-6 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ne : a ≠ b := by simp [a,b]
  let S : Finset (Fin n) := {a,b}
  have ha : deg (model n) a = n := by rw [deg,model_zero h]; simp
  have hb : deg (model n) b = 2 := by
    rw [deg,model_one h]
    exact card_pair ne
  have hs : S.card = 2 := card_pair ne
  have rest : ∑ i ∈ Sᶜ, deg (model n) i = Sᶜ.card * 4 := by
    rw [show Sᶜ.card * 4 = ∑ _ ∈ Sᶜ, (4:ℕ) by simp]
    apply sum_congr rfl
    intro i hi
    simp only [S,mem_compl,mem_insert,mem_singleton,a,b,Fin.ext_iff] at hi
    exact model_degree h i (by omega)
  have hsum : ∑ i ∈ S, deg (model n) i = n+2 := by
    simp [S,ne,ha,hb]
  have := compl_card S
  rw [← split_total (model n) S,hsum,rest]
  omega

theorem upper (h : 5 ≤ n) : ∃ E : Edges n, Saturated E 5 ∧ E.card = 5*n-6 := by
  refine ⟨pairs (model n),?_,(pairs_total _).trans (model_total h)⟩
  rw [criterion,graph_pairs]
  exact model_good h

#print axioms BipartiteSat.Five.model_good
#print axioms BipartiteSat.Five.model_total
#print axioms BipartiteSat.Five.upper
end
end BipartiteSat.Five
