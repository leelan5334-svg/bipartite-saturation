import BipartiteSat.General.Degree

/-! Partition one vertex class into p universal vertices, d named vertices,
and all remaining vertices. The named vertices support the regular block. -/
namespace BipartiteSat.General
open Finset
open scoped Classical
noncomputable section
variable {m n p d : ℕ}

structure Side (m p d : ℕ) where
  hubs : Finset (Fin m)
  emb : Fin d ↪ Fin m
  size : hubs.card = p
  sep : Disjoint hubs (univ.map emb)

theorem side_exists (h : p + d ≤ m) : Nonempty (Side m p d) := by
  let e := Fin.castLEEmb (show d ≤ m by omega)
  have big : p ≤ (univ.map e)ᶜ.card := by
    rw [card_compl,Fintype.card_fin,card_map,card_univ,Fintype.card_fin]
    omega
  obtain ⟨H,sub,card⟩ := exists_subset_card_eq big
  exact ⟨H,e,card,disjoint_left.mpr fun _ h₁ h₂ => mem_compl.mp (sub h₁) h₂⟩

namespace Side
variable (L : Side m p d)
def body := univ.map L.emb
def rest := (L.hubs ∪ L.body)ᶜ

@[simp] theorem body_size : L.body.card = d := by simp [body]

@[simp] theorem in_body {i : Fin m} : i ∈ L.body ↔ ∃ a, L.emb a=i := by simp [body]

@[simp] theorem in_rest {i : Fin m} : i ∈ L.rest ↔ i ∉ L.hubs ∧ i ∉ L.body := by
  rw [rest,mem_compl,mem_union,not_or]

theorem named (a : Fin d) : L.emb a ∈ L.body := L.in_body.mpr ⟨a,rfl⟩

theorem separate : Disjoint L.hubs L.body := L.sep

theorem not_hub (a : Fin d) : L.emb a ∉ L.hubs :=
  fun h => disjoint_left.mp L.separate h (L.named a)

theorem split_rest : Disjoint L.hubs L.rest :=
  disjoint_left.mpr fun _ h₁ h₂ => (L.in_rest.mp h₂).1 h₁

include L in
theorem size_le : p+d ≤ m := by
  have h := card_le_univ (L.hubs ∪ L.body)
  rwa [card_union_of_disjoint L.separate,L.size,L.body_size,Fintype.card_fin] at h

theorem rest_size : L.rest.card = m-p-d := by
  rw [rest,card_compl,Fintype.card_fin,card_union_of_disjoint L.separate,L.size,L.body_size]
  omega

theorem three (i : Fin m) : i ∈ L.hubs ∨ i ∈ L.body ∨ i ∈ L.rest := by
  rw [in_rest]
  tauto

theorem total (f : Fin m → ℕ) {a b c : ℕ} (hh : ∀ i ∈ L.hubs, f i=a)
    (hb : ∀ i ∈ L.body, f i=b) (hr : ∀ i ∈ L.rest, f i=c) :
    (∑ i, f i) = p*a+d*b+(m-p-d)*c := by
  have sumH : ∑ i ∈ L.hubs, f i = p*a := by
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,Nat.cast_id,L.size]
  have sumB : ∑ i ∈ L.body, f i = d*b := by
    rw [sum_congr rfl hb,sum_const,nsmul_eq_mul,Nat.cast_id,L.body_size]
  have sumR : ∑ i ∈ L.rest, f i = (m-p-d)*c := by
    rw [sum_congr rfl hr,sum_const,nsmul_eq_mul,Nat.cast_id,L.rest_size]
  rw [← sum_add_sum_compl (L.hubs ∪ L.body) f,sum_union L.separate,sumH,sumB]
  exact congrArg (_ + ·) sumR
end Side

#print axioms BipartiteSat.General.side_exists
#print axioms BipartiteSat.General.Side.total
end
end BipartiteSat.General
