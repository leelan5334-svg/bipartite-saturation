import BipartiteSat.General.Arithmetic
import BipartiteSat.General.Blocks

/-! Attainment, including the range in which at most one orientation fits. -/
namespace BipartiteSat.General
open Finset
open scoped Classical
noncomputable section
variable {m n p r d : ℕ}

theorem small_graph (hr : m < r) (p n : ℕ) :
    ∃ g : Table m n, ordinary g (p+1) (r+1) ∧ (edges g).card=m*n-(m-p)*(n-r) := by
  obtain ⟨H,_,hH⟩ := exists_subset_card_eq
    (show min m p ≤ (univ : Finset (Fin m)).card by simp)
  obtain ⟨K,_,hK⟩ := exists_subset_card_eq
    (show min n r ≤ (univ : Finset (Fin n)).card by simp)
  let g : Table m n := fun i j => i ∈ H ∨ j ∈ K
  have degree (i) (hi : i ∉ H) : deg g i=min n r := by
    have eq : nbr g i = K := by ext j; simp [g,hi]
    rw [deg,eq,hK]
  refine ⟨g,ordinary_iff.mpr ⟨not_or.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · exact no_copy H (by omega) (fun i hi => (degree i hi).trans_le (min_le_right _ _))
  · rintro ⟨_,T,_,size,_⟩
    have := card_le_univ T
    rw [Fintype.card_fin] at this
    omega
  · intro x y hn
    have hx : x ∉ H := fun h => hn (.inl h)
    have hy : y ∉ K := fun h => hn (.inr h)
    have a := card_le_univ (insert x H)
    have b := card_le_univ (insert y K)
    rw [card_insert_of_notMem hx,Fintype.card_fin] at a
    rw [card_insert_of_notMem hy,Fintype.card_fin] at b
    exact .inl (full_face H (by omega) (fun _ hi _ => .inl hi)
      ((degree x hx).trans (by omega)) hn)
  · have e : edges g = (Hᶜ ×ˢ Kᶜ)ᶜ := by
      ext ⟨i,j⟩
      simp [g,or_iff_not_imp_left]
    rw [e,card_compl,Fintype.card_prod,card_product,card_compl,card_compl,
        Fintype.card_fin,Fintype.card_fin,hH,hK]
    rw [show m-min m p=m-p by omega,show n-min n r=n-r by omega]

theorem size_identity (hr : r ≤ n) (hm : m ≤ n) (hd : p+d ≤ m) :
    p*n+d*r+(m-p-d)*(n-d) + gain (m+n-p-r) d = m*n := by
  have e₁ := congrArg (· * n) (show p+d+(m-p-d)=m by omega)
  have e₂ := congrArg (d * ·) (show r+(n-r)=n by omega)
  have e₃ := congrArg ((m-p-d) * ·) (show d+(n-d)=n by omega)
  unfold gain
  rw [show m+n-p-r-d=(n-r)+(m-p-d) by omega]
  nlinarith only [e₁,e₂,e₃]

theorem attain_at (hp : p ≤ r) (hr : r ≤ m) (hm : m ≤ n)
    (hd : r-p ≤ d) (ha : d ≤ m-p) (room : d=m-p ∨ n-r≤d) :
    ∃ g : Table m n, ordinary g (p+1) (r+1) ∧
      (edges g).card + gain (m+n-p-r) d = m*n := by
  obtain ⟨L⟩ := side_exists (show p+d ≤ m by omega)
  obtain ⟨R⟩ := side_exists (show p+d ≤ n by omega)
  obtain ⟨c,hc⟩ := regular_exists hd
  refine ⟨mix L R c,mix_ordinary L R c hp hm hc room,?_⟩
  rw [mix_size L R c hp hc]
  exact size_identity (hr.trans hm) hm L.size_le

theorem upper (hp : p ≤ r) (hm : m ≤ n) :
    ∃ g : Table m n, ordinary g (p+1) (r+1) ∧ (edges g).card = optimum m n p r := by
  unfold optimum
  split_ifs with hr
  · obtain ⟨hd,ha,room⟩ := peak_spec hp hr hm
    obtain ⟨g,ok,eq⟩ := attain_at hp hr hm hd ha room
    exact ⟨g,ok,by omega⟩
  · exact small_graph (lt_of_not_ge hr) p n

def minimum (m n : ℕ) (P : Table m n → Prop) (e : ℕ) : Prop :=
  (∃ g, P g ∧ (edges g).card=e) ∧ ∀ g, P g → e ≤ (edges g).card

/-- The unordered ordinary and strong minima coincide, for all sizes. -/
theorem sharp (hp : p ≤ r) (hm : m ≤ n) :
    minimum m n (fun g => ordinary g (p+1) (r+1)) (optimum m n p r) ∧
    minimum m n (fun g => semisat g (p+1) (r+1)) (optimum m n p r) := by
  obtain ⟨g,ho,he⟩ := upper hp hm
  have lo (f : Table m n) (h : semisat f (p+1) (r+1)) :=
    lower hp hm (semisat_iff.mp h)
  exact ⟨⟨⟨g,ho,he⟩,fun f h => lo f (ordinary_implies h)⟩,
    ⟨⟨g,ordinary_implies ho,he⟩,lo⟩⟩

#print axioms BipartiteSat.General.small_graph
#print axioms BipartiteSat.General.attain_at
#print axioms BipartiteSat.General.upper
#print axioms BipartiteSat.General.sharp
end
end BipartiteSat.General
