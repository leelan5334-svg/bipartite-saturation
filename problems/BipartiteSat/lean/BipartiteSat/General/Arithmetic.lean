import BipartiteSat.General.Rank

/-! The integer maximum of the two rank bounds. -/
namespace BipartiteSat.General
variable {p r m n H x y a b : ℕ}

def gain (H x : ℕ) := x * (H-x)

def cut (a b H : ℕ) := min b (max a (H/2))

def peak (m n p r : ℕ) := cut (r-p) (m-p) (m+n-p-r)

def optimum (m n p r : ℕ) :=
  if r ≤ m then m*n - gain (m+n-p-r) (peak m n p r)
  else m*n - (m-p)*(n-r)

theorem up_gain (hxy : x ≤ y) (hs : x+y ≤ H) : gain H x ≤ gain H y := by
  let k := H-x-y
  have hx : H-x = y+k := by dsimp [k]; omega
  have hy : H-y = x+k := by dsimp [k]; omega
  unfold gain
  rw [hx,hy]
  nlinarith [Nat.mul_le_mul_right k hxy]

theorem down_gain (hy : y ≤ H) (hxy : x ≤ y) (hs : H ≤ x+y) :
    gain H y ≤ gain H x := by
  have h := up_gain (H:=H) (x:=H-y) (y:=H-x) (by omega) (by omega)
  unfold gain at *
  rw [Nat.sub_sub_self hy,Nat.sub_sub_self (hxy.trans hy),Nat.mul_comm _ y,
    Nat.mul_comm _ x] at h
  exact h

theorem best_cut (h : b ≤ H) (ha : a ≤ x) (hb : x ≤ b) :
    gain H x ≤ gain H (cut a b H) := by
  unfold cut
  rcases lt_trichotomy x (min b (max a (H/2))) with lt | eq | gt
  · exact up_gain lt.le (by omega)
  · rw [eq]
  · exact down_gain (hb.trans h) gt.le (by omega)

theorem peak_spec (hp : p ≤ r) (hr : r ≤ m) (hm : m ≤ n) :
    r-p ≤ peak m n p r ∧ peak m n p r ≤ m-p ∧
      (peak m n p r = m-p ∨ n-r ≤ peak m n p r) := by
  unfold peak cut
  omega

theorem gain_bound (hp : p ≤ r) (hr : r ≤ m) (hm : m ≤ n)
    (ha : r-p ≤ x) (hb : x ≤ m-p) :
    gain (m+n-p-r) x ≤ gain (m+n-p-r) (peak m n p r) :=
  best_cut (by omega) ha hb

theorem control {u v e : ℕ} (hp : p ≤ r) (hr : r ≤ m) (hm : m ≤ n)
    (hu : u ≤ m-p) (hv : v ≤ n-p)
    (one : m*n ≤ e + u*(n-r) + v*min (m-r) (m-p-u))
    (two : m*n ≤ e + v*(m-r) + u*min (n-r) (n-p-v)) :
    m*n ≤ e + gain (m+n-p-r) (peak m n p r) := by
  rw [Nat.add_assoc] at one two
  by_cases low : max u v ≤ r-p
  · refine one.trans (Nat.add_le_add_left ?_ e)
    refine le_trans ?_ (gain_bound hp hr hm (x:=r-p) le_rfl (by omega))
    unfold gain
    rw [show m+n-p-r-(r-p) = (n-r)+(m-r) by omega, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul (by omega) (min_le_left _ _))
  rcases le_total v u with left | right
  · refine one.trans (Nat.add_le_add_left ?_ e)
    refine le_trans ?_ (gain_bound hp hr hm (x:=u) (by omega) hu)
    unfold gain
    rw [show m+n-p-r-u = (n-r)+(m-p-u) by omega, Nat.mul_add]
    exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul left (min_le_right _ _))
  refine two.trans (Nat.add_le_add_left ?_ e)
  by_cases mid : v ≤ m-p
  · refine le_trans ?_ (gain_bound hp hr hm (x:=v) (by omega) mid)
    unfold gain
    rw [show m+n-p-r-v = (m-r)+(n-p-v) by omega, Nat.mul_add]
    exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul right (min_le_right _ _))
  refine le_trans ?_ (gain_bound hp hr hm (x:=m-p) (by omega) le_rfl)
  refine le_trans (Nat.add_le_add (le_refl _)
    (Nat.mul_le_mul hu (min_le_right (n-r) (n-p-v)))) ?_
  have d₁ : v = (m-p)+(v-(m-p)) := by omega
  have d₂ : (n-r) = (m-r)+(n-p-v)+(v-(m-p)) := by omega
  unfold gain
  rw [show m+n-p-r-(m-p) = n-r by omega,d₂]
  have h := Nat.mul_le_mul_left (v-(m-p)) (show m-r ≤ m-p by omega)
  exact (show v*(m-r) = ((m-p)+(v-(m-p)))*(m-r) by
    exact congrArg (· * (m-r)) d₁) ▸ (by nlinarith)

theorem lower {g : Table m n} (hp : p ≤ r) (hm : m ≤ n) (hg : Strong g p r) :
    optimum m n p r ≤ (edges g).card := by
  obtain ⟨u,v,hu,hv,one,two⟩ := rank_bounds hg hp
  unfold optimum
  split_ifs with hr
  · have := control hp hr hm hu hv one two
    omega
  · rw [show m-r = 0 by omega, Nat.zero_min, Nat.mul_zero] at one
    have := Nat.mul_le_mul_right (n-r) hu
    omega

#print axioms BipartiteSat.General.best_cut
#print axioms BipartiteSat.General.control
#print axioms BipartiteSat.General.lower
end BipartiteSat.General
