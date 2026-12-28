import BipartiteSat.General.Statement
import BipartiteSat.General.Balanced

/-! A formula with no cases. It quantifies the saving over the ordered minimum. -/
namespace BipartiteSat.General
variable {p r m n k s t : ℕ}

theorem also_peak (hp : p ≤ r) (hr : r ≤ m) (hm : m ≤ n)
    (hk : k = min (m-r) ((r-p-(n-m))/2)) :
    gain (m+n-p-r) (peak m n p r) = gain (m+n-p-r) (m-p-k) := by
  by_cases large : r-p ≤ n-m
  · have e : peak m n p r = m-p-k := by unfold peak cut; omega
    rw [e]
  by_cases small : k=m-r
  · have e : peak m n p r = m-p-k := by unfold peak cut; omega
    rw [e]
  obtain ⟨_,hi,_⟩ := peak_spec hp hr hm
  exact le_antisymm (at_center (by omega) (by omega) (by omega))
    (gain_bound hp hr hm (by omega) (by omega))

theorem savings (hp : p ≤ r) (hr : r ≤ m) (hm : m ≤ n)
    (hk : k = min (m-r) ((r-p-(n-m))/2)) :
    gain (m+n-p-r) (peak m n p r) = (m-p)*(n-r)+k*(r-p-(n-m)-k) := by
  rw [also_peak hp hr hm hk,gain,show m+n-p-r-(m-p-k)=n-r+k by omega]
  by_cases large : r-p ≤ n-m
  · rw [show k=0 by omega]
    simp
  have a := congrArg (· * (n-r)) (show (m-p-k)+k=m-p by omega)
  have b := congrArg (k * ·) (show (n-r)+(r-p-(n-m)-k)=m-p-k by omega)
  nlinarith only [a,b]

theorem closed (hs : 1 ≤ s) (ht : s ≤ t) (hm : m ≤ n) :
    optimum m n (s-1) (t-1) = UnorderedBiclique.answer m n s t := by
  have hp : s-1 ≤ t-1 := by omega
  unfold optimum UnorderedBiclique.answer
  split_ifs with hr
  · rw [savings hp hr hm rfl,show t-1-(s-1)=t-s by omega]
    simp only [Nat.sub_sub]
  · simp [show m-(t-1)=0 by omega]

#print axioms BipartiteSat.General.savings
#print axioms BipartiteSat.General.closed
end BipartiteSat.General
