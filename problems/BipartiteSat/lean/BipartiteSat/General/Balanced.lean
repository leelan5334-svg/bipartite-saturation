import BipartiteSat.General.Sharp

/-! The two regimes in a balanced host, and the large-order formula. -/
namespace BipartiteSat.General
variable {p r n a H x : ℕ}

theorem half_product (a : ℕ) :
    (a/2)*(a-a/2)=a^2/4 := by
  generalize eq : a/2=b
  rcases (show a=2*b ∨ a=2*b+1 by omega) with h|h
  · rw [show a-b=b by omega,h]
    rw [show (2*b)^2=4*(b*b) by ring]
    omega
  · rw [show a-b=b+1 by omega,h]
    rw [show (2*b+1)^2=4*(b*(b+1))+1 by ring]
    omega

theorem at_center (hx : x ≤ H) (ha : H ≤ a+a) (hb : a+a ≤ H+1) :
    gain H x ≤ gain H a := by
  rcases lt_or_ge x a with h|h
  · exact up_gain h.le (by omega)
  · exact down_gain hx h (by omega)

theorem balanced_formula (hp : p ≤ r) (hn : r+(r-p)/2 ≤ n) :
    optimum n n p r = (p+r)*n - (p+r)^2/4 := by
  have hr : r ≤ n := by omega
  obtain ⟨_,hd,_⟩ := peak_spec hp hr le_rfl
  let a := (p+r)/2
  have cent : gain (n+n-p-r) (peak n n p r) = gain (n+n-p-r) (n-a) := by
    dsimp [a]
    exact le_antisymm (at_center (by omega) (by omega) (by omega))
      (gain_bound hp hr le_rfl (by omega) (by omega))
  have h₁ : a ≤ n := by dsimp [a]; omega
  have h₂ : p+r-a ≤ n := by dsimp [a]; omega
  have e₁ := congrArg (· * n) (show (n-a)+a=n by omega)
  have e₂ := congrArg ((n-a) * ·) (show (n+n-p-r-(n-a))+(p+r-a)=n by omega)
  have e₃ := congrArg (· * (p+r-a)) (show (n-a)+a=n by omega)
  have e₄ := congrArg (· * n) (show (p+r-a)+a=p+r by dsimp [a]; omega)
  have eq : gain (n+n-p-r) (n-a) + (p+r)*n = n*n + a*(p+r-a) := by
    unfold gain
    nlinarith only [e₁,e₂,e₃,e₄]
  have hh : a*(p+r-a)=(p+r)^2/4 := half_product _
  rw [optimum,ite_eq_left hr,cent]
  omega

theorem balanced_small (hp : p ≤ r) (hr : r ≤ n) (hn : n < r+(r-p)/2) :
    optimum n n p r = n*n-2*(r-p)*(n-r) := by
  have h : peak n n p r = r-p := by unfold peak cut; omega
  rw [optimum,ite_eq_left hr,h,gain,show n+n-p-r-(r-p)=2*(n-r) by omega]
  congr 1
  ring

theorem balanced_tiny (hn : n < r) : optimum n n p r = n*n := by
  rw [optimum,ite_eq_right (not_le.mpr hn),Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero,Nat.sub_zero]

theorem balanced (hp : p ≤ r) (hn : r+(r-p)/2 ≤ n) :
    minimum n n (fun g => ordinary g (p+1) (r+1)) ((p+r)*n - (p+r)^2/4) ∧
    minimum n n (fun g => semisat g (p+1) (r+1)) ((p+r)*n - (p+r)^2/4) := by
  rw [← balanced_formula hp hn]
  exact sharp hp le_rfl

#print axioms BipartiteSat.General.balanced_formula
#print axioms BipartiteSat.General.balanced_small
#print axioms BipartiteSat.General.balanced_tiny
#print axioms BipartiteSat.General.balanced
end BipartiteSat.General
