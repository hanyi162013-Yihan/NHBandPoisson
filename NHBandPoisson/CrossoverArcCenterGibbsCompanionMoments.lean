module

public import NHBandPoisson.CrossoverArcCenterGibbsComparison
public import NHBandPoisson.CrossoverArcCompanionRegularMoments
public import NHBandPoisson.CrossoverArcCompanionRadialMeasurable
public import NHBandPoisson.CrossoverArcCompanionRegularRadial

/-! Uniform moments for the exact radial companion on the regular increment
chart under the normalized, nonlinear Gibbs amplitude law. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => (RingIncrements (l+1)×(Fin (l+1)→ℝ))

theorem exists_integral_pow_crossoverArcCenterGibbs_and_tangent_companion_le
    (T K : ℝ) {n : ℕ} (hn : 0<n) :
    ∃ r q M W₀ : ℝ, 0<r ∧ 0<q ∧ 0<M ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ {W B : ℝ} (hW : 0<W), W₀≤W → (l+1:ℝ)/W≤T → 0≤B →
      ∀ (a g : Fin (l+1)→ℂ) (w : ℂ), (l+1:ℝ)*(‖w‖+4*B)≤K →
      (∀ i,‖a i‖≤B) → (∀ i,‖g i‖≤1) → (∀ i,‖a i+w*g i‖^2≤q) →
      ∀ (y : Ω[l]→Fin (l+1)→ℝ), Measurable y → ∀ S : Set Ω[l], MeasurableSet S →
      (∀ z∈S, ∀ i, |z.1.val i|≤r ∧ |y z i|≤r) →
      let μ := (crossoverArcCenterReferenceLaw l hW : Measure Ω[l])
      let F := S.indicator (fun z ↦ crossoverArcCenteredCompanionReadout z.1.val (y z) a g w
        (crossoverArcCompanionRadialMean k a g w (y z)))
      (Integrable (fun z ↦ ‖F z‖^n) μ ∧ (∫ z,‖F z‖^n ∂μ)≤M) ∧
      (Integrable (fun z ↦ ‖F z‖^(n*2)) (crossoverArcCenterTangentLaw l W) ∧
        (∫ z,‖F z‖^(n*2) ∂crossoverArcCenterTangentLaw l W)≤M) := by
  obtain ⟨η,M,hη,hM,H⟩ := exists_integral_pow_crossoverArcCenteredCompanionReadout_regular_le T K (n*2)
  obtain ⟨rG,D,W₀,hrG,hD,hTransfer⟩ := exists_integral_crossoverArcCenterReferenceLaw_regular_le_tangent T
  obtain ⟨s,u,C,hs,hu,hu',_,N₀,hRad⟩ := exists_crossoverArcCompanionRadialMean_regular
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hu.le hu').eventually_le_const
    (show 0<η/4 by positivity))
  let r := min (min η rG) (s/2)
  let q := min (1/2) (η/4)
  refine ⟨r,q,max (D*Real.sqrt M) M,W₀,lt_min (lt_min hη hrG) (half_pos hs),lt_min (by norm_num) (by positivity),
    by positivity,max N₀ N₁,?_⟩
  intro k hk l hl W B hW hWidth hRatio hB a g w hBudget ha hg hSource y hy S hS hreg μ F
  let γ := crossoverArcCenterTangentLaw l W
  let b (z : Ω[l]) := z.1.val
  let ξ (z : Ω[l]) := ringFreeIncrements z.1
  let R (z : Ω[l]) := crossoverArcCompanionRadialMean k a g w (y z)
  have hb : Measurable b := measurable_subtype_coe.comp measurable_fst
  have hξ : Measurable ξ := continuous_ringFreeIncrements.measurable.comp measurable_fst
  have hR : Measurable R := (measurable_crossoverArcCompanionRadialMean k a g w).comp hy
  have hpin (z : Ω[l]) : b z=Fin.snoc (α:=fun _ ↦ ℝ) (ξ z) (-∑ i,ξ z i) :=
    (fin_snoc_free_eq_of_zero_sum z.1.val z.1.property).symm
  have hLaw : γ.map ξ=ginibreScalarTangentFreeLaw l 0 W := by
    change ((quadraticRingGaussianIncrementLaw 0 W l : Measure (RingIncrements (l+1))).prod (crossoverRankOneInnovationLaw l : Measure (Fin (l+1)→ℝ))).map
      (ringFreeIncrements ∘ Prod.fst)=_
    rw [← Measure.map_map continuous_ringFreeIncrements.measurable measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    rfl
  have hreg' (z : Ω[l]) (hz : z∈S) (i) : |b z i|≤η ∧ |y z i|≤η ∧ ‖R z i-1‖≤η := by
    have hrη : r≤η := (min_le_left _ _).trans (min_le_left _ _)
    have hstep := hreg z hz
    have hyPair : |y z ((finRotate (l+1)).symm i)|+|y z i|≤s := by
      have hr : r≤s/2 := min_le_right _ _
      linarith only [(hstep ((finRotate (l+1)).symm i)).2,(hstep i).2,hr]
    have hrad := (hRad k ((le_max_left _ _).trans hk) l a g w (y z) i ((hSource i).trans (min_le_left _ _)) hyPair).2.2
    refine ⟨(hstep i).1.trans hrη,(hstep i).2.trans hrη,hrad.trans ?_⟩
    have huN := hN₁ (k+1) (((le_max_right _ _).trans hk).trans (Nat.le_succ _))
    linarith only [(hSource i).trans (min_le_right _ _),huN]
  have hm := H l hl hW hRatio hB a g w hBudget hg ha γ ξ b y R hξ hLaw hb hy hR hpin S hS hreg'
  have hpow (z : Ω[l]) : (‖F z‖^n)^2=‖F z‖^(n*2) := (pow_mul _ _ _).symm
  have hJ := Complex.continuous_ofReal.measurable.comp ((continuous_crossoverRankOnePhysicalReciprocalJacobian (l:=l)).measurable.comp hb)
  have hD' := continuous_id.matrix_det.measurable.comp (measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy hR)
  have hN := continuous_id.matrix_det.measurable.comp (measurable_crossoverArcCenteredCompanionMatrix hl a g w hb hy hR)
  have hF : Measurable F := ((hJ.mul (hN.div hD')).div_const _).indicator hS
  have hLp : MemLp (fun z ↦ ‖F z‖^n) 2 γ := (memLp_two_iff_integrable_sq (hF.norm.pow_const n).aestronglyMeasurable).mpr
    (by simp_rw [hpow]; exact hm.1)
  have hoff (z : Ω[l]) (hz : z.1∉incrementCube (l+1) rG) : ‖F z‖^n=0 := by
    have hzs : z∉S := fun h ↦ hz fun i ↦ ((hreg z h i).1.trans (min_le_left _ _)).trans (min_le_right _ _)
    simp [F,hzs,hn.ne']
  obtain ⟨hi,hbound⟩ := hTransfer l hl hW hWidth hRatio _ (fun z ↦ pow_nonneg (norm_nonneg _) _) hoff hLp
  refine ⟨⟨hi,(hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD.le)).trans (le_max_left _ _)⟩,
    ⟨hm.1,hm.2.trans (le_max_right _ _)⟩⟩
  simp_rw [hpow]
  exact hm.2

theorem exists_integral_pow_crossoverArcCenterGibbsCompanion_regular_le
    (T K : ℝ) {n : ℕ} (hn : 0<n) :
    ∃ r q M W₀ : ℝ, 0<r ∧ 0<q ∧ 0<M ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 →
      ∀ {W B : ℝ} (hW : 0<W), W₀≤W → (l+1:ℝ)/W≤T → 0≤B →
      ∀ (a g : Fin (l+1)→ℂ) (w : ℂ), (l+1:ℝ)*(‖w‖+4*B)≤K →
      (∀ i,‖a i‖≤B) → (∀ i,‖g i‖≤1) → (∀ i,‖a i+w*g i‖^2≤q) →
      ∀ (y : Ω[l]→Fin (l+1)→ℝ), Measurable y → ∀ S : Set Ω[l], MeasurableSet S →
      (∀ z∈S, ∀ i, |z.1.val i|≤r ∧ |y z i|≤r) →
      let μ := (crossoverArcCenterReferenceLaw l hW : Measure Ω[l])
      let F := S.indicator (fun z ↦ crossoverArcCenteredCompanionReadout z.1.val (y z) a g w
        (crossoverArcCompanionRadialMean k a g w (y z)))
      Integrable (fun z ↦ ‖F z‖^n) μ ∧ (∫ z,‖F z‖^n ∂μ)≤M := by
  obtain ⟨r,q,M,W₀,hr,hq,hM,N,H⟩ := exists_integral_pow_crossoverArcCenterGibbs_and_tangent_companion_le T K hn
  refine ⟨r,q,M,W₀,hr,hq,hM,N,?_⟩
  intro k hk l hl W B hW hWidth hRatio hB a g w hBudget ha hg hSource y hy S hS hreg
  exact (H k hk l hl hW hWidth hRatio hB a g w hBudget ha hg hSource y hy S hS hreg).1

end NHBandPoisson
