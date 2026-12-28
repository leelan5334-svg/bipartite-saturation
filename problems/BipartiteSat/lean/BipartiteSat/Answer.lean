import BipartiteSat.Full
import BipartiteSat.Minimum
import BipartiteSat.Upper

/-! Ordinary unordered saturation, with both orientations allowed. -/
namespace BipartiteSat.Five
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {g : R n}

theorem lower_matrix (h : Good g) (hn : 1000000000000000000 ≤ n) :
    5*n ≤ total g + 6 := by
  by_contra! bad
  have sm : total g + 7 ≤ 5*n := by omega
  have pos : 0 < n := by omega
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  obtain ⟨x,_,dx⟩ := exists_min_image univ (deg g) ne
  obtain ⟨y,_,dy⟩ := exists_min_image univ (deg (rev g)) ne
  have a (i) := dx i (mem_univ i)
  have b (j) := dy j (mem_univ j)
  by_cases low : min (deg g x) (deg (rev g) y) < 4
  · rcases le_total (deg g x) (deg (rev g) y) with le|le
    · exact pivot_impossible (g := g) (x := x)
        ⟨h,a,fun j => le.trans (b j),by omega,sm,by omega⟩
    · exact pivot_impossible (g := rev g) (x := y)
        ⟨h.flip,b,fun i => le.trans (a i),by omega,by rwa [total_rev],by omega⟩
  · have hd : High g := fun i => le_trans (by omega : 4 ≤ deg g x) (a i)
    have hd' : High (rev g) := fun j => le_trans (by omega : 4 ≤ deg (rev g) y) (b j)
    have := high_bound h hd hd' hn
    omega

theorem lower (hn : 1000000000000000000 ≤ n) (E : Edges n) (h : Saturated E 5) :
    5*n-6 ≤ E.card := by
  have t := lower_matrix ((criterion E).mp h) hn
  rw [total_graph] at t
  omega

theorem exact_five (hn : 1000000000000000000 ≤ n) : ExactAt n 5 (5*n-6) :=
  ⟨upper (by omega),lower hn⟩

theorem solved : FirstTarget := by
  refine ⟨1000000000000000000,?_⟩
  intro n hn
  exact exact_five hn

#print axioms BipartiteSat.Five.lower_matrix
#print axioms BipartiteSat.Five.lower
#print axioms BipartiteSat.Five.exact_five
#print axioms BipartiteSat.Five.solved
end
end BipartiteSat.Five
