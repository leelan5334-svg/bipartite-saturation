import BipartiteSat.General.Tests

/-! Read all edge entries and the first family of linear measurements.
A known edge forced to zero can be omitted from a measurement. -/
namespace BipartiteSat.General
open Finset Module
open scoped Classical
noncomputable section
abbrev Grid (m n : ℕ) := Fin m → Vec n
variable {m n p r : ℕ} {g : Table m n}
variable {A : Finset (Form m)} {B : Finset (Form n)}

def edges (g : Table m n) : Finset (Fin m × Fin n) := univ.filter fun e => g e.1 e.2
@[simp] theorem mem_edges {x : Fin m} {y : Fin n} : (x,y) ∈ edges g ↔ g x y := by simp [edges]

theorem transpose_count (g : Table m n) : (edges (tr g)).card = (edges g).card := by
  have eq : (edges (tr g)).image Prod.swap = edges g := by
    ext ⟨x,y⟩
    simp [edges,tr,Prod.swap]
  rw [← eq,card_image_of_injective _ Prod.swap_injective]

def col (F : Grid m n) (y : Fin n) : Vec m := fun i => F i y

def blocked (h : Ready g p r A) (q : ↥A) := (h.valid q q.property).2.choose

theorem blocked_spec (h : Ready g p r A) (q : ↥A) :
    FreeOn g r q (blocked h q) := (h.valid q q.property).2.choose_spec

abbrev FirstSpace (h : Ready g p r A) :=
  (↥(edges g) → ℚ) × ((q : ↥A) → ↥(blocked h q)ᶜ → ℚ)

def first (h : Ready g p r A) : Grid m n →ₗ[ℚ] FirstSpace h where
  toFun F := (fun e => F e.val.1 e.val.2,fun q j => q.val (col F j.val))
  map_add' F G := by
    apply Prod.ext
    · rfl
    · funext q j
      exact map_add q.val (col F j.val) (col G j.val)
  map_smul' c F := by
    apply Prod.ext
    · rfl
    · funext q j
      exact map_smul q.val c (col F j.val)

theorem first_size (h : Ready g p r A) :
    finrank ℚ (FirstSpace h) = (edges g).card + A.card*(n-r) := by
  have step (q : ↥A) : finrank ℚ (↥(blocked h q)ᶜ → ℚ) = n-r := by
    rw [finrank_pi,Fintype.card_coe,card_compl,Fintype.card_fin,(blocked_spec h q).1]
  rw [finrank_prod,finrank_pi,Fintype.card_coe,finrank_pi_fintype]
  simp [step]

theorem grid_size (m n : ℕ) : finrank ℚ (Grid m n) = m*n := by
  rw [finrank_pi_fintype]
  simp

theorem edge_zero (h : Ready g p r A) {F : Grid m n} (hF : F ∈ LinearMap.ker (first h))
    {i : Fin m} {j : Fin n} (e : g i j) : F i j = 0 := by
  have h₀ := LinearMap.mem_ker.mp hF
  exact congrFun (congrArg Prod.fst h₀) ⟨(i,j),mem_edges.mpr e⟩

theorem col_silent (h : Ready g p r A) {F : Grid m n} (hF : F ∈ LinearMap.ker (first h))
    (j : Fin n) : col F j ∈ silent A := by
  intro q hq
  let t : ↥A := ⟨q,hq⟩
  by_cases outside : j ∈ blocked h t
  · exact (blocked_spec h t).2 j outside (col F j) fun _ e => edge_zero h hF e
  have h₀ := LinearMap.mem_ker.mp hF
  exact congrFun (congrFun (congrArg Prod.snd h₀) t) ⟨j,mem_compl.mpr outside⟩

/-- The output of a row functional lies in any subspace containing all columns. -/
theorem row_in_span {W : Submodule ℚ (Vec m)} (F : Grid m n) (q : Form n)
    (cols : ∀ j, col F j ∈ W) : (fun i => q (F i)) ∈ W := by
  let unit := fun j k : Fin n => if k=j then (1:ℚ) else 0
  have decompose (v : Vec n) : v = ∑ j, v j • unit j := by
    ext k
    simp [Finset.sum_apply,unit]
  have eq : (fun i => q (F i)) = ∑ j, q (unit j) • col F j := by
    funext i
    calc q (F i)
      _ = q (∑ j, F i j • unit j) := congrArg q (decompose (F i))
      _ = _ := by simp [map_sum,Finset.sum_apply,col,mul_comm]
  rw [eq]
  exact W.sum_mem fun j _ => W.smul_mem _ (cols j)

#print axioms BipartiteSat.General.first_size
#print axioms BipartiteSat.General.col_silent
#print axioms BipartiteSat.General.row_in_span
end
end BipartiteSat.General
