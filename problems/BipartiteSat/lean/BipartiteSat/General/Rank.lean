import BipartiteSat.General.Readout

/-! The second measurements on the kernel of the first. -/
namespace BipartiteSat.General
open Finset Module
open scoped Classical
noncomputable section
variable {m n p r : ℕ} {g : Table m n}
variable {A : Finset (Form m)} {B : Finset (Form n)}

abbrev LastSpace (A : Finset (Form m)) (k : Ready (tr g) p r B) :=
  (q : ↥B) → ↥(zeros (silent A) (blocked k q))

def second (h : Ready g p r A) (k : Ready (tr g) p r B) :
    ↥(LinearMap.ker (first h)) →ₗ[ℚ] LastSpace A k where
  toFun F q := ⟨fun i => q.val (F.val i),
    row_in_span F.val q.val (col_silent h F.property),
    fun i hi => (blocked_spec k q).2 i hi (F.val i) (fun j e => edge_zero h F.property e)⟩
  map_add' F D := by
    funext q
    apply Subtype.ext
    funext i
    exact map_add q.val (F.val i) (D.val i)
  map_smul' c F := by
    funext q
    apply Subtype.ext
    funext i
    exact map_smul q.val c (F.val i)

/-- Every input on which both stages vanish is the zero matrix. -/
theorem last_injective (h : Ready g p r A) (k : Ready (tr g) p r B)
    (hg : Strong g p r) : Function.Injective (second h k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro F eq
  have rows (i) : F.val i ∈ silent B := by
    intro q hq
    exact congrFun (congrArg Subtype.val (congrFun eq ⟨q,hq⟩)) i
  apply Subtype.ext
  funext i j
  change F.val i j = 0
  by_cases edge : g i j
  · exact edge_zero h F.property edge
  rcases hg i j edge with left | right
  · exact recover left (f := col F.val j) (fun _ e => edge_zero h F.property e)
      (h.enough _ (col_silent h F.property j))
  · exact recover right (f := F.val i) (fun _ e => edge_zero h F.property e)
      (k.enough _ (rows i))

theorem second_size (h : Ready g p r A) (k : Ready (tr g) p r B) (hp : p ≤ r) :
    finrank ℚ (LastSpace A k) ≤ B.card * min (m-r) (m-p-A.card) := by
  rw [finrank_pi_fintype]
  have per (q : ↥B) (_ : q ∈ (univ : Finset ↥B)) :
      finrank ℚ (zeros (silent A) (blocked k q)) ≤ min (m-r) (m-p-A.card) := by
    have size := (blocked_spec k q).1
    obtain ⟨a,b⟩ := reduced h (blocked k q) (by omega)
    omega
  refine (sum_le_sum per).trans_eq ?_
  simp

theorem first_inequality (h : Ready g p r A) (k : Ready (tr g) p r B)
    (hp : p ≤ r) (hg : Strong g p r) :
    m*n ≤ (edges g).card + A.card*(n-r) + B.card*min (m-r) (m-p-A.card) := by
  have f := (first h).finrank_range_add_finrank_ker
  have left := ((LinearMap.range (first h)).finrank_le).trans_eq (first_size h)
  have right := (LinearMap.finrank_le_finrank_of_injective
    (last_injective h k hg)).trans (second_size h k hp)
  rw [grid_size] at f
  omega

theorem room_bound (h : Ready g p r A) : A.card ≤ m-p := by
  by_cases hp : p ≤ m
  · have := test_count h hp
    omega
  · have sub : (univ : Finset (Fin m)).card ≤ p := by simp; omega
    have d := dim_zeros h.rich univ sub
    rw [card_univ,Fintype.card_fin] at d
    have := h.room
    omega

/-- Both orders use exactly the same two integer parameters. No largeness
or freeness is required, and unequal vertex classes are allowed. -/
theorem rank_bounds (hg : Strong g p r) (hp : p ≤ r) :
    ∃ u v : ℕ, u ≤ m-p ∧ v ≤ n-p ∧
      m*n ≤ (edges g).card + u*(n-r) + v*min (m-r) (m-p-u) ∧
      m*n ≤ (edges g).card + v*(m-r) + u*min (n-r) (n-p-v) := by
  obtain ⟨A,h⟩ := choose_tests g p r
  obtain ⟨B,k⟩ := choose_tests (tr g) p r
  refine ⟨A.card,B.card,room_bound h,room_bound k,first_inequality h k hp hg,?_⟩
  have h₂ := first_inequality k h hp hg.flip
  rwa [transpose_count,Nat.mul_comm n m] at h₂

#print axioms BipartiteSat.General.last_injective
#print axioms BipartiteSat.General.first_inequality
#print axioms BipartiteSat.General.rank_bounds
end
end BipartiteSat.General
