import BipartiteSat.General.Local

/-! Greedily select a finite family of identities. A nonredundant
identity lowers dimension by at least one. -/
namespace BipartiteSat.General
open Finset Polynomial Module
open scoped Classical
noncomputable section
variable {m n p r : ℕ} {g : Table m n}

def silent (B : Finset (Form m)) : Submodule ℚ (Vec m) where
  carrier := {f | ∀ q ∈ B, q f = 0}
  zero_mem' := fun q _ => map_zero q
  add_mem' {f h} hf hh q hq := by rw [map_add,hf q hq,hh q hq,add_zero]
  smul_mem' a f hf q hq := by rw [map_smul,hf q hq,smul_zero]

@[simp] theorem mem_silent {B : Finset (Form m)} {f : Vec m} :
    f ∈ silent B ↔ ∀ q ∈ B, q f = 0 := Iff.rfl

structure Ready (g : Table m n) (p r : ℕ) (B : Finset (Form m)) : Prop where
  valid : ∀ q ∈ B, Valid g p r q
  room : B.card + finrank ℚ (silent B) ≤ m
  enough : ∀ f ∈ silent B, ∀ q, Valid g p r q → q f = 0

theorem dim_vec (m : ℕ) : finrank ℚ (Vec m) = m := by
  rw [finrank_pi,Fintype.card_fin]

theorem choose_tests (g : Table m n) (p r : ℕ) :
    ∃ B, Ready g p r B := by
  let feasible (B : Finset (Form m)) :=
    (∀ q ∈ B, Valid g p r q) ∧ B.card + finrank ℚ (silent B) ≤ m
  let sizes := (range (m+1)).filter fun k => ∃ B, feasible B ∧ B.card=k
  have allowed {B} (h : feasible B) : B.card ∈ sizes :=
    mem_filter.mpr ⟨mem_range.mpr (by have := h.2; omega),B,h,rfl⟩
  have start : feasible ∅ := by
    have h : finrank ℚ (silent (∅ : Finset (Form m))) ≤ m :=
      (Submodule.finrank_le _).trans_eq (dim_vec m)
    simp [feasible,h]
  have non : sizes.Nonempty := ⟨_,allowed start⟩
  obtain ⟨B,⟨good,room⟩,top⟩ := (mem_filter.mp (max'_mem sizes non)).2
  refine ⟨B,good,room,?_⟩
  intro f hf q hq
  by_contra e
  have nq : q ∉ B := fun h => e ((mem_silent.mp hf) q h)
  have lt : silent (insert q B) < silent B := by
    constructor
    · intro v hv t ht
      exact (mem_silent.mp hv) t (mem_insert_of_mem ht)
    · intro le
      exact e ((mem_silent.mp (le hf)) q (mem_insert_self _ _))
  have drop := Submodule.finrank_lt_finrank_of_lt lt
  have bigger : feasible (insert q B) := by
    refine ⟨?_,?_⟩
    · intro t h
      rcases mem_insert.mp h with rfl|h
      · exact hq
      · exact good _ h
    · rw [card_insert_of_notMem nq]
      omega
  have maxi : (insert q B).card ≤ B.card := (le_max' sizes _ (allowed bigger)).trans_eq top.symm
  rw [card_insert_of_notMem nq] at maxi
  omega

def zeros (K : Submodule ℚ (Vec m)) (T : Finset (Fin m)) : Submodule ℚ (Vec m) where
  carrier := {f | f ∈ K ∧ ∀ i ∈ T, f i = 0}
  zero_mem' := ⟨K.zero_mem,fun _ _ => rfl⟩
  add_mem' {f h} hf hh := ⟨K.add_mem hf.1 hh.1,fun i hi =>
    by simp [hf.2 i hi,hh.2 i hi]⟩
  smul_mem' a f hf := ⟨K.smul_mem a hf.1,fun i hi => by simp [hf.2 i hi]⟩

theorem dim_zeros {K : Submodule ℚ (Vec m)}
    (rich : ∀ P : ℚ[X], P.degree < p → evalVec m P ∈ K) (T : Finset (Fin m))
    (size : T.card ≤ p) : finrank ℚ (zeros K T) + T.card ≤ finrank ℚ K := by
  induction T using Finset.induction_on with
  | empty =>
    have sub : zeros K ∅ ≤ K := fun _ hv => hv.1
    simpa using Submodule.finrank_mono sub
  | @insert a T ha ih =>
    have bound := size
    rw [card_insert_of_notMem ha] at size ⊢
    have sub : zeros K (insert a T) < zeros K T := by
      constructor
      · intro f hf
        exact ⟨hf.1,fun i hi => hf.2 _ (mem_insert_of_mem hi)⟩
      · let f : Vec m := fun i => if i=a then 1 else 0
        let P := Lagrange.interpolate (insert a T) node f
        have degree : P.degree < p := (Lagrange.degree_interpolate_lt f (different (insert a T))).trans_le
          (by exact_mod_cast bound)
        have values (i : Fin m) (hi : i ∈ insert a T) : evalVec m P i = f i :=
          Lagrange.eval_interpolate_at_node f (different _) hi
        have hP : evalVec m P ∈ zeros K T := by
          refine ⟨rich P degree,?_⟩
          intro i hi
          have ne : i ≠ a := by intro h; subst i; contradiction
          rw [values i (mem_insert_of_mem hi)]
          exact ite_eq_right ne
        intro le
        have eq := (le hP).2 a (mem_insert_self _ _)
        rw [values _ (mem_insert_self _ _)] at eq
        simp [f] at eq
    have := Submodule.finrank_lt_finrank_of_lt sub
    have := ih (by omega)
    omega

theorem dim_plain (T : Finset (Fin m)) :
    finrank ℚ (zeros (⊤ : Submodule ℚ (Vec m)) T) + T.card ≤ m := by
  have h := dim_zeros (p := T.card) (K := ⊤) (fun _ _ => Submodule.mem_top) T le_rfl
  rwa [finrank_top,dim_vec] at h

theorem Ready.rich {B : Finset (Form m)} (h : Ready g p r B) (P : ℚ[X])
    (hp : P.degree < p) : evalVec m P ∈ silent B :=
  fun q hq => (h.valid q hq).1 P hp

theorem reduced {B : Finset (Form m)} (h : Ready g p r B)
    (T : Finset (Fin m)) (hp : p ≤ T.card) :
    finrank ℚ (zeros (silent B) T) + p + B.card ≤ m ∧
    finrank ℚ (zeros (silent B) T) + T.card ≤ m := by
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq hp
  have mono : zeros (silent B) T ≤ zeros (silent B) U :=
    fun _ hf => ⟨hf.1,fun i hi => hf.2 i (sub hi)⟩
  have all : zeros (silent B) T ≤ zeros (⊤ : Submodule ℚ (Vec m)) T :=
    fun _ hf => ⟨Submodule.mem_top,hf.2⟩
  have := Submodule.finrank_mono mono
  have := Submodule.finrank_mono all
  have := dim_zeros h.rich U card.le
  have := dim_plain T
  have := h.room
  omega

theorem test_count {B : Finset (Form m)} (h : Ready g p r B) (hp : p ≤ m) :
    B.card + p ≤ m := by
  have h₀ : p ≤ (univ : Finset (Fin m)).card := by simpa using hp
  have := (reduced h univ h₀).1
  omega

#print axioms BipartiteSat.General.choose_tests
#print axioms BipartiteSat.General.reduced
end
end BipartiteSat.General
