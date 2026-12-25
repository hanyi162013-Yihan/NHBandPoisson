module

public import NHBandPoisson.PoissonNearDiscardMean
public import NHBandPoisson.PoissonNearDiskTransfer

/-! Reducing all losses in the selection of Section 7.3 to the mark
estimate of Step 5, Lemma 6.2(i) and the path half of Proposition C.1. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def poissonCutGood {W L : ℕ} (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (A : BandMatrix W L)
    (c : ℝ) (j : P.LeafEigenvalue W) : Prop :=
  PoissonGoodRoot (P.leafMatrix (cutPeriodicWrap A) j.1) (core j.1)
    (orderedEigenvalues (P.leafMatrix (cutPeriodicWrap A) j.1) j.2) c

/-- Expected number of eigenvalues failing the good-mark test in Step 5. -/
def PoissonNearBadMarks : Prop :=
  ∀ (δ : ℝ) (W L : ℕ→ℕ) (z : ℕ→ℂ) (P : ∀ n,OpenPathPartition (L n)),
    PoissonNearCut δ W L z P → ∀ R>0,∀ ε>0,∃ c>0,∀ᶠ n in atTop,
      (∫⁻ A,poissonBadLoss ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A)
        R (poissonCutGood (P n) (poissonCutCore W P n) A c) ∂matrixLaw (W n) (L n))≤ENNReal.ofReal ε

theorem poisson_retained_of_losses {W L : ℕ} (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j)))
    {z u : ℂ} {s K r c ρ ε : ℝ} (hu : ‖u‖≤K) (hρ : 0<ρ) (hε : 0≤ε)
    (hBad : (∫⁻ A,poissonBadLoss (P.unfoldedRingLeafEigenvalues s z A)
      (K+r) (poissonCutGood P core A c) ∂matrixLaw W L)≤ENNReal.ofReal (ε/3))
    (hMult : (∫⁻ A,poissonMultipleLoss (P.unfoldedRingLeafEigenvalues s z A)
      (K+r+1) ∂matrixLaw W L)≤ENNReal.ofReal (ε/3))
    (hCross : (∫⁻ A,poissonCrossLoss Sigma.fst (P.unfoldedRingLeafEigenvalues s z A)
      (K+r) (2*ρ) ∂matrixLaw W L)≤ENNReal.ofReal (ε/3)) :
    ∃ H : BandMatrix W L→ℝ≥0∞,(∫⁻ A,H A ∂matrixLaw W L)≤ENNReal.ofReal ε ∧
      ∀ᵐ A ∂matrixLaw W L,∃ S,P.PoissonRetained core A z u s (K+r) ρ c r S ∧
        ENNReal.ofReal (configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u (r-ρ))≤
          (S.card:ℝ≥0∞)+H A := by
  let Y := (P.unfoldedRingLeafEigenvalues s z : BandMatrix W L→P.LeafEigenvalue W→ℂ)
  have hY : Measurable Y := P.measurable_unfoldedRingLeafEigenvalues s z
  let H A := poissonBadLoss (Y A) (K+r) (poissonCutGood P core A c)+poissonMultipleLoss (Y A) (K+r+1)+
    poissonCrossLoss Sigma.fst (Y A) (K+r) (2*ρ)
  refine ⟨H,?_,ae_of_all _ fun A ↦ exists_poisson_retained_subset (Y A) (poissonCutGood P core A c) hu hρ⟩
  unfold H
  rw [lintegral_add_right _ (measurable_poissonCrossLoss Sigma.fst hY _ _),
    lintegral_add_right _ (measurable_poissonMultipleLoss hY _)]
  refine (add_le_add (add_le_add hBad hMult) hCross).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem exists_poisson_pair_radius {R ε ρ₀ : ℝ} (hε : 0<ε) (hρ₀ : 0<ρ₀) :
    ∃ η>0,∃ ρ>0,ρ≤ρ₀ ∧ ρ≤1 ∧ Real.pi*(2*ρ)^2≤η ∧ (Real.pi*R^2+1)*(2*η)≤ε/3 := by
  let η := ε/(6*(Real.pi*R^2+1))
  have hη : 0<η := by unfold η; positivity
  let ρ := min ρ₀ (min 1 (Real.sqrt (η/Real.pi)/2))
  have hρ : 0<ρ := by unfold ρ; positivity
  have h := le_min_iff.mp (show ρ≤min ρ₀ (min 1 (Real.sqrt (η/Real.pi)/2)) from le_rfl)
  refine ⟨η,hη,ρ,hρ,h.1,(le_min_iff.mp h.2).1,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ Real.pi_pos,← Real.le_sqrt (by positivity) (by positivity)]
    linarith [(le_min_iff.mp h.2).2]
  · unfold η
    exact le_of_eq (by field_simp; ring)

set_option maxHeartbeats 2200000 in
theorem poissonNearRetention_of_bad_marks
    (hLowerAll : ∀ δ : ℝ,0<δ → δ<1 → ∃ a>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,a≤bulkMeanDensityLimit W z)
    (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    (hOpen : PoissonColumnOnePoint finiteOpenDensity)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hMarks : PoissonNearBadMarks) : PoissonNearRetention := by
  intro δ W L z P hCut K hK r hr ε hε ρ₀ hρ₀
  have hδ := hCut.delta_pos
  have hδ' := hCut.delta_lt
  have hW := hCut.width
  have hL := hCut.length
  have hz := hCut.center
  have hb := hCut.aspect
  have hNear := hCut.near
  have hP := hCut.sizes
  have hGrow := tendsto_width_of_poissonAspectRoot_near hb hNear
  let t := poissonCutScale W L z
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
  have hSN (n : ℕ) : a*((W n*L n:ℕ):ℝ)≤t n^2 := by
    rw [he,mul_comm a]
    exact mul_le_mul_of_nonneg_left (hν n) (hN₀ n).le
  have hR : 0<K+r := add_pos hK hr
  obtain ⟨c,hc,hBad⟩ := hMarks δ W L z P hCut (K+r) hR (ε/3) (by positivity)
  obtain ⟨η,hη,ρ,hρ,hρle,hρ₁,hArea,hBound⟩ := exists_poisson_pair_radius (R:=K+r) hε hρ₀
  have hMean := poissonNear_leafWindowMean hOpen hδ hδ' ha hW hL₁ hb hNear P hP hz hν hνlim
    ht htop he (R:=K+r+2) (lt_min zero_lt_one hη)
  have hMult := (poissonNear_pathDiskMoments_tendsto hδ hδ' ha (hMultiple δ hδ hδ')
    P hz ht htop hSN hW hL₁ hGrow hb hP (R:=K+r+1) (by positivity)).2
  refine ⟨c,hc,ρ,hρ,hρle,?_⟩
  filter_upwards [hMean,hBad,hMult.eventually (gt_mem_nhds (by positivity : 0<ε/3))]
    with n hmean hbad hmult u hu
  apply poisson_retained_of_losses (P n) (poissonCutCore W P n) hu hρ hε.le hbad
  · exact (lintegral_poissonMultipleLoss_le (W:=W n) (P n) (ht n) (z n) (K+r+1)).trans (ENNReal.ofReal_le_ofReal hmult.le)
  · let Y := ((P n).unfoldedRingLeafEigenvalues (t n) (z n) :
      BandMatrix (W n) (L n)→(P n).LeafEigenvalue (W n)→ℂ)
    have hY : Measurable Y := (P n).measurable_unfoldedRingLeafEigenvalues (t n) (z n)
    refine le_trans (poisson_close_pairs_small (μ:=matrixLaw (W n) (L n)) Sigma.fst hY
      (fun i j hij ↦ indepFun_unfoldedRingLeafEigenvalues (P n) (t n) (z n) hij)
      hR hρ hη hρ₁ hArea ?_) (ENNReal.ofReal_le_ofReal hBound)
    intro v b _ hv
    have hsub : ball v b⊆closedBall (0:ℂ) (K+r+2) := by
      intro w hw
      rw [mem_closedBall]
      rw [mem_ball] at hw
      exact (dist_triangle w v 0).trans (by rw [dist_zero_right]; linarith)
    exact hmean (ball v b) measurableSet_ball hsub

/-- Matching no longer appears as an input. The analytic estimates left
are exactly the two one-point estimates, the short-path multiple-hit
bound, the core column estimate, and the good-mark estimate. -/
theorem poissonNearDiskComparison_of_column_estimates
    (hLowerAll : ∀ δ : ℝ,0<δ → δ<1 → ∃ a>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,a≤bulkMeanDensityLimit W z)
    (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    (hRing : PoissonColumnOnePoint finiteRingDensity) (hOpen : PoissonColumnOnePoint finiteOpenDensity)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hDecay : PoissonNearColumnDecay) (hMarks : PoissonNearBadMarks) :
    PoissonNearDiskComparison :=
  poissonNearDiskComparison_of_residue_estimates hLowerAll hRate
    (poissonNearOnePoint_of_column hRing) hOpen hDecay
    (poissonNearRetention_of_bad_marks hLowerAll hRate hOpen hMultiple hMarks)

end NHBandPoisson
