module

public import NHBandPoisson.RevisedOpenJointTail

/-! The open comparison in Appendix C, with both cutoffs removed.
The marked losses sum to at most 2W⁻⁸ using the individual block cap.
The coefficientwise bound costs at most 3W³ for the spectral loss. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Finset
open scoped Topology

namespace NHBandPoisson.RevisedOpen

variable {k n : ℕ} {δ θ T r : ℝ} {z : ℂ}

theorem tail_bounds (hc : CutScale δ θ T) (h : ∀ w∈ball z r,Ready (k+1) δ (‖w‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hs : n+1≤(k+1)^2) (hr : 0<r) (A : Finset (Fin (n+1))) :
    TailBounds k n A θ (8*T) 6 z r := by
  rw [show (6:ℝ)=3*2 by norm_num]
  apply tailBounds_of_marks (by omega) hs hr (by norm_num)
  refine (sum_le_sum fun i _ ↦ mark_loss hc h hδ' hn hs hr A i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,mul_inv_cancel₀
    (by positivity : ((n+1:ℕ):ℝ)≠0),mul_one]

theorem openTableTails : OpenTableTails := by
  intro δ hδ hδ'
  have h₀ : 0<δ/2 := by positivity
  have h₁ : δ/2≤1 := by linarith
  obtain ⟨θ,T,hc⟩ := cutScale_exists h₀ h₁
  refine ⟨θ,by linarith [hc.half],hc.lt,8*T,by linarith [hc.one],6,by norm_num,?_⟩
  intro L
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ready_eventually h₀ h₁)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 2] with k hk hw n hn hs z hz
  filter_upwards [self_mem_nhdsWithin,small_disk_bulk hδ hz] with r hr hb
  exact tail_bounds hc (fun w hw ↦ hK (k+1) (by omega) _ (sq_nonneg _) (by linarith [hb w hw]))
    h₁ (by omega) hs hr _

theorem openColumnComparison : OpenActiveColumnComparison :=
  openComparison_of_tableTails openTableTails

end NHBandPoisson.RevisedOpen
