import BipartiteSat.Simple
import BipartiteSat.Anchor

/-! Completing the high minimum degree branch. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n} {x y u v : Fin n}

def Sole (g : R n) (x v : Fin n) :=
  g x v ∧ 4 < deg (rev g) v ∧ ∀ w, g x w → 4 < deg (rev g) w → w = v

private theorem either_side (h : Good g) (dx : deg g x = 4) (xy : g x y)
    (hv : Sole g x v) (hu : Sole (rev g) y u) {j : Fin n} (hn : ¬g x j) :
    (N g x ⊆ N g u ∧ g u j) ∨ co (rev g) j v = 4 := by
  rcases h.fill x j hn with ⟨p,pj,c⟩ | ⟨q,xq,c⟩
  · have sub := sub_of_eq dx c
    have py := memN.mp (sub (memN.mpr xy))
    have eq := hu.2.2 p py (co_large c pj hn)
    subst p
    exact .inl ⟨sub,pj⟩
  · have eq := hv.2.2 q xq (co_large c xq hn)
    subst q
    exact .inr c

private theorem links (h : Good g) (hd : High g) (hd' : High (rev g))
    (sm : total g + 5 ≤ 5*n) (dx : deg g x = 4) (xy : g x y)
    (hv : Sole g x v) (hu : Sole (rev g) y u) :
    N g x ⊆ N g u ∧ ∀ j, ¬g u j → co (rev g) j v = 4 := by
  have sub : N g x ⊆ N g u := by
    by_contra bad
    have all (j : Fin n) (hj : j ∈ (N g x)ᶜ) : co (rev g) j v = 4 := by
      have hn : ¬g x j := by simpa using hj
      exact (either_side h dx xy hv hu hn).resolve_left (fun e => bad e.1)
    have count := one_anchor (s := N g x) (g := g) (memN.mpr hv.1)
      (fun i => dx.le.trans (hd i)) (fun j => dx.le.trans (hd' j)) all
    have := compl_card (N g x)
    unfold deg at dx
    rw [dx] at count
    omega
  refine ⟨sub,?_⟩
  intro j hj
  have hn : ¬g x j := fun e => hj (memN.mp (sub (memN.mpr e)))
  exact (either_side h dx xy hv hu hn).resolve_left (fun e => hj e.2)

private theorem covered (h : Good g) (uv : g u v) :
    (∀ i ∈ (N (rev g) v)ᶜ, ∃ j ∈ (N g u)ᶜ, g i j) ∨
    (∀ j ∈ (N g u)ᶜ, ∃ i ∈ (N (rev g) v)ᶜ, g i j) := by
  by_contra! no
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := no
  have ni : ¬g i v := by simpa using hi
  have nj : ¬g u j := by simpa using hj
  have a : N g i ⊆ N g u := by
    intro w hw
    by_contra out
    exact hi' w (mem_compl.mpr out) (memN.mp hw)
  have b : N (rev g) j ⊆ N (rev g) v := by
    intro w hw
    by_contra out
    exact hj' w (mem_compl.mpr out) ((memN (g := rev g)).mp hw)
  rcases h.fill i j (hi' j hj) with ⟨p,hp,c⟩|⟨p,hp,c⟩
  · have pv : g p v := (memN (g := rev g)).mp (b (memN.mpr hp))
    exact added_neighbour h.left c a pv uv ni nj hp
  · have up : g u p := memN.mp (a (memN.mpr hp))
    exact added_neighbour (g := rev g) h.right c b up uv nj ni hp

theorem simple_bound (h : Good g) (hd : High g) (hd' : High (rev g))
    (hx : x ∈ special g) (hy : y ∈ special (rev g)) (xy : g x y) :
    5*n ≤ total g + 4 := by
  by_contra! low
  have sm : total g + 5 ≤ 5*n := by omega
  obtain ⟨v,hv⟩ := only_high hx
  obtain ⟨u,hu⟩ := only_high hy
  obtain ⟨a,b⟩ := links h hd hd' sm (mem_special.mp hx).1 xy hv hu
  obtain ⟨_,c⟩ := links h.flip hd' hd (by rwa [total_rev]) (mem_special.mp hy).1 xy hu hv
  have uv : g u v := memN.mp (a (memN.mpr hv.1))
  rcases covered h uv with p|p
  · have chargeY : (N (rev g) v)ᶜ.card ≤ inc (rev g) (N g u)ᶜ (N (rev g) v)ᶜ := by
      rw [← inc_swap g]
      exact outside_charge _ _ _ p
    have hh := charge (g := rev g) hd' uv b chargeY
    rw [total_rev] at hh
    omega
  · have chargeX : (N g u)ᶜ.card ≤ inc g (N (rev g) v)ᶜ (N g u)ᶜ := by
      rw [inc_swap]
      exact outside_charge _ _ _ p
    have hh := charge hd uv c chargeX
    omega

theorem high_bound (h : Good g) (hd : High g) (hd' : High (rev g))
    (hn : 1000000000000000000 ≤ n) : 5*n ≤ total g + 4 := by
  by_contra! bad
  obtain ⟨i,hi,j,hj,ij⟩ := adjacent h hd hd' (by omega) hn
  exact (not_le.mpr bad) (simple_bound h hd hd' hi hj ij)

#print axioms BipartiteSat.Five.simple_bound
#print axioms BipartiteSat.Five.high_bound
end
end BipartiteSat.Five
