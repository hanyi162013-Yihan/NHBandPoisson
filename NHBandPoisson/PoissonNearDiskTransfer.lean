module

public import NHBandPoisson.PoissonNearCut

/-! Recover the coupled disk estimate in the near-critical range
from the two one-point inputs, column decay and the path discard estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 2600000 in
theorem poissonNearDiskComparison_of_residue_estimates
    (hLowerAll : ∀ δ : ℝ,0<δ → δ<1 → ∃ a>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,a≤bulkMeanDensityLimit W z)
    (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    (hRing : PoissonNearOnePoint) (hOpen : PoissonColumnOnePoint finiteOpenDensity)
    (hDecay : PoissonNearColumnDecay) (hKeep : PoissonNearRetention) :
    PoissonNearDiskComparison := by
  intro δ hδ hδ' W L z hW hL hz hGrow hb hNear P hP t K hK r hr ε hε
  have hCut : PoissonNearCut δ W L z P := ⟨hδ,hδ',hW,hL,hz,hb,hNear,hP⟩
  obtain ⟨a,ha,hLower⟩ := hLowerAll δ hδ hδ'
  let ν n := bulkMeanDensityLimit (W n) (z n)
  have hν (n : ℕ) : a≤ν n := hLower _ (hW n) _ (hz n)
  have hνlim := tendsto_bulkDensity_of_growingWidthRate hRate hδ hδ' hGrow hz
  have hL₁ (n : ℕ) : 1≤L n := (by decide : 1≤4).trans (hL n)
  have hN : Tendsto (fun n ↦ W n*L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ (hL₁ n)) hGrow
  have hN₀ (n : ℕ) : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW n) (hL₁ n)
  have ht n : 0<t n := Real.sqrt_pos_of_pos (mul_pos (hN₀ n) (ha.trans_le (hν n)))
  have he n : t n^2=((W n*L n:ℕ):ℝ)*ν n := Real.sq_sqrt
    (mul_nonneg (hN₀ n).le (ha.le.trans (hν n)))
  have hlo n : Real.sqrt a*Real.sqrt ((W n*L n:ℕ):ℝ)≤t n := by
    rw [← Real.sqrt_mul ha.le,mul_comm a]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le)
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono hlo
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop
      (Real.sqrt_pos_of_pos ha))
  have hs : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,poissonAspectRoot,inv_div] using tendsto_inv_atTop_zero.comp hb
  let η := ε/10
  have hη : 0<η := by unfold η; positivity
  obtain ⟨ρ₀,hρ₀,hρ₁,hArea⟩ := poisson_inner_disk_area_loss hη hr
  obtain ⟨c,hc,ρ,hρ,hrho,hRet⟩ := hKeep δ W L z P hCut K hK r hr η hη ρ₀ hρ₀
  obtain ⟨d,hd,C,hC,D,hD,hCol⟩ := hDecay δ W L z P hCut (K+r) (add_pos hK hr)
  have hMiss := tendsto_poissonMissBound_of_column_decay hW hL₁ hb hNear P
    (poissonCutCore W P) z t (R:=K+r) hρ hc (Real.sqrt_pos_of_pos ha)
    (Eventually.of_forall hlo) hd hC hD hCol
  have hX := poissonFullRange_unfoldedWindowMean hRing hRate hδ hδ' ha hLower hW hL₁ hs
    (add_pos hK hr).le hη
  have hY := poissonNear_leafWindowMean hOpen hδ hδ' ha hW hL₁ hb hNear P hP hz hν hνlim
    ht htop he (R:=K+r) hη
  filter_upwards [hX,hY,hRet,hMiss.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))]
    with n hnX hnY hnR hnM u hu
  obtain ⟨H,hH,hS⟩ := hnR u hu
  have hMatch := (P n).poisson_disk_L1_le_of_retained (poissonCutCore W P n)
    (z:=z n) (u:=u) (r:=r) (hW n) (ht n) hρ (hrho.trans hρ₁) hc hη.le hη.le hH hnM.le hS
  let x (A : BandMatrix (W n) (L n)) := configurationDiskCount
    (fun i ↦ (t n:ℂ)*(orderedEigenvalues A i-z n)) u r
  let y (b : ℝ) (A : BandMatrix (W n) (L n)) := configurationDiskCount
    ((P n).unfoldedRingLeafEigenvalues (t n) (z n) A) u b
  let μ := matrixLaw (W n) (L n)
  have hx : (∫ A,x A ∂μ)-volume.real (ball u r)≤η := by
    unfold x
    simp_rw [configurationDiskCount_eq_finitePointWindowCount]
    exact (le_abs_self _).trans (hnX _ (hz n) _ measurableSet_ball (poisson_disk_subwindow hu le_rfl)).le
  have hy (b : ℝ) (hb' : b≤r) : |(∫ A,y b A ∂μ)-volume.real (ball u b)|≤η :=
    hnY (ball u b) measurableSet_ball (poisson_disk_subwindow hu hb')
  refine hMatch.trans ?_
  change (∫ A,x A ∂μ)+(∫ A,y r A ∂μ)-2*(∫ A,y (r-ρ) A ∂μ)+2*(η+η)≤ε
  have h₁ := (abs_le.mp (hy r le_rfl)).2
  have h₂ := (abs_le.mp (hy (r-ρ) (sub_le_self r hρ.le))).1
  linarith [hArea ρ hρ hrho u,show ε=10*η by unfold η; ring]

end NHBandPoisson
