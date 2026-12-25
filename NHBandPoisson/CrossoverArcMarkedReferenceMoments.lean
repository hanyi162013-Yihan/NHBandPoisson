module

public import NHBandPoisson.CrossoverArcCenterRegularReferenceMoments
public import NHBandPoisson.CrossoverArcGaussianCompanionMoments

/-! Uniform regular-chart moments for any sequence of bounded marks. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => RingIncrements (l+1) × (Fin (l+1)→ℝ)
local notation "G[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

def crossoverArcCenterMarkedReferenceValue {l : ℕ} (k : ℕ) (W : ℝ)
    (w : ℂ) (m : ℤ) (a g : Fin (l+1)→ℂ) (x : Ω[l]) : ℂ :=
  let b := x.1.val
  let y (i : Fin (l+1)) :=
    crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let β (i : Fin (l+1)) := ε*a i
  crossoverArcCenteredCompanionReadout b y β g (ε*w)
    (crossoverArcCompanionRadialMean k β g (ε*w) y)

theorem measurable_crossoverArcCenterMarkedReferenceValue {l : ℕ} (hl : 3≤l+1)
    (k : ℕ) (W : ℝ) (w : ℂ) (m : ℤ) (a g : Fin (l+1)→ℂ) :
    Measurable (crossoverArcCenterMarkedReferenceValue k W w m a g) := by
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let β (i : Fin (l+1)) := ε*a i
  let b (z : Ω[l]) := z.1.val
  let y (z : Ω[l]) (i : Fin (l+1)) := crossoverRankOneScalarReference 0 W z.2 i+crossoverRankOneWindingMean (l+1) m
  let R (z : Ω[l]) := crossoverArcCompanionRadialMean k β g (ε*w) (y z)
  have hb : Measurable b := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable y := measurable_pi_iff.mpr fun i ↦
    (((measurable_pi_apply i).comp (continuous_crossoverRankOneScalarReference 0 W).measurable).comp measurable_snd).add_const _
  have hR : Measurable R := (measurable_crossoverArcCompanionRadialMean k β g (ε*w)).comp hy
  have hJ := Complex.continuous_ofReal.measurable.comp
    (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb)
  have hD := continuous_id.matrix_det.measurable.comp (measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy hR)
  have hN := continuous_id.matrix_det.measurable.comp (measurable_crossoverArcCenteredCompanionMatrix hl β g (ε*w) hb hy hR)
  exact (hJ.mul (hN.div hD)).div_const _

def crossoverArcCenterMarkedRegularReferenceValue {l : ℕ} (ρ : ℝ) (k : ℕ) (W : ℝ)
    (w : ℂ) (m : ℤ) (a g : Fin (l+1)→ℂ) : Ω[l]→ℂ :=
  (crossoverArcCenterRegularReferenceChart W m ρ).indicator
    (crossoverArcCenterMarkedReferenceValue k W w m a g)

def crossoverArcCutGaussianMarkedCompanion {l : ℕ} (ρ : ℝ) (k : ℕ)
    (m : ℤ) (w : ℂ) (a g : Fin (l+1)→ℂ) (x : G[l]) : ℂ :=
  crossoverArcCenterMarkedRegularReferenceValue ρ k (k+1) w m a g
    (crossoverArcGaussianCompanionCoordinates (k+1) x)

theorem exists_eventually_integral_pow_crossoverArcCenterMarkedRegularReferenceValue_both_laws_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (a g : ∀ j,Fin (l j+1)→ℂ) (hg : ∀ j i,‖g j i‖≤1) {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B)
    {n : ℕ} (hn : 0<n) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ ρ≤r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let W := (k j+1:ℝ)
      let μ := (crossoverArcCenterReferenceLaw (l j) (show 0<W by positivity) : Measure Ω[l j])
      let F := crossoverArcCenterMarkedRegularReferenceValue ρ (k j) W w m (a j) (g j)
      (Integrable (fun z ↦ ‖F z‖^n) μ ∧ (∫ z,‖F z‖^n ∂μ)≤M) ∧
      (Integrable (fun z ↦ ‖F z‖^(n*2)) (crossoverArcCenterTangentLaw (l j) W) ∧
        (∫ z,‖F z‖^(n*2) ∂crossoverArcCenterTangentLaw (l j) W)≤M) := by
  let L (j : ℕ) : ℝ := l j+1
  let W (j : ℕ) : ℝ := k j+1
  let ε (j : ℕ) := (Real.sqrt (L j*W j))⁻¹
  let T := τ+1
  let K := Real.sqrt T*(‖w‖+4*B)
  have hW (j : ℕ) : 0<W j := by unfold W; positivity
  have hL (j : ℕ) : 0<L j := by unfold L; positivity
  have hε (j : ℕ) : 0≤ε j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hWidth : Tendsto W atTop atTop := tendsto_atTop_mono (fun j ↦ le_add_of_nonneg_right (by norm_num : 0≤(1:ℝ)))
    (tendsto_natCast_atTop_atTop.comp hk)
  have hprod : Tendsto (fun j ↦ L j*W j) atTop atTop := tendsto_atTop_mono
    (fun j ↦ le_mul_of_one_le_left (hW j).le (by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) (l j)])) hWidth
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hprod)
  have hqLim : Tendsto (fun j ↦ (ε j*(B+‖w‖))^2) atTop (𝓝 0) := by simpa using (hεlim.mul_const (B+‖w‖)).pow 2
  obtain ⟨r,q,M,W₀,hr,hq,hM,N,H⟩ := exists_integral_pow_crossoverArcCenterGibbs_and_tangent_companion_le T K hn
  refine ⟨r,M,hr,hM,?_⟩
  intro ρ hρ
  filter_upwards [hk.eventually_ge_atTop N,hWidth.eventually_ge_atTop W₀,
    hRatio.eventually_le_const (lt_add_one τ),hqLim.eventually_le_const hq] with j hj hWide htime hSmall
  intro m
  let y (z : Ω[l j]) (i : Fin (l j+1)) := crossoverRankOneScalarReference 0 (W j) z.2 i+crossoverRankOneWindingMean (l j+1) m
  let S := crossoverArcCenterRegularReferenceChart (l:=l j) (W j) m ρ
  have hy : Measurable y := measurable_pi_iff.mpr fun i ↦
    (((measurable_pi_apply i).comp (continuous_crossoverRankOneScalarReference 0 (W j)).measurable).comp measurable_snd).add_const _
  have hnorm (v : ℂ) : ‖(ε j:ℂ)*v‖=ε j*‖v‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hε j)]
  have hbase (i) : ‖(ε j:ℂ)*a j i‖≤ε j*B := (hnorm _).le.trans (mul_le_mul_of_nonneg_left (ha j i) (hε j))
  have hK : L j*(‖(ε j:ℂ)*w‖+4*(ε j*B))≤K := by
    have hs : (L j*ε j)^2=L j/W j := by
      unfold ε
      rw [mul_pow,inv_pow,Real.sq_sqrt (mul_nonneg (hL j).le (hW j).le)]
      field_simp [(hL j).ne',(hW j).ne']
    have h := Real.le_sqrt_of_sq_le (hs.le.trans htime)
    rw [hnorm]
    calc
      _ = (L j*ε j)*(‖w‖+4*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hsrc (i) : ‖(ε j:ℂ)*a j i+((ε j:ℂ)*w)*g j i‖^2≤q := by
    rw [mul_assoc,← mul_add,hnorm]
    refine (pow_le_pow_left₀ (mul_nonneg (hε j) (norm_nonneg _)) (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (ha j i) ?_)) (hε j)) 2).trans hSmall
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg j i)
  exact H (k j) hj (l j) (hl j) (hW j) hWide htime (mul_nonneg (hε j) hB)
    (fun i ↦ (ε j:ℂ)*a j i) (g j) ((ε j:ℂ)*w) hK hbase (hg j) hsrc y hy S
    (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)
    (fun z hz i ↦ ⟨((le_add_of_nonneg_right (abs_nonneg _)).trans (hz i)).trans hρ,
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hz i)).trans hρ⟩)


theorem exists_eventually_integral_pow_crossoverArcCutGaussianMarkedCompanion_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (a g : ∀ j,Fin (l j+1)→ℂ) (hg : ∀ j i,‖g j i‖≤1)
    {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B) {n : ℕ} (hn : 0<n) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ ρ≤r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let ν := crossoverGaussianBlockLaw (l j+1)
      let F := crossoverArcCutGaussianMarkedCompanion ρ (k j) m w (a j) (g j)
      Integrable (fun z ↦ ‖F z‖^(n*2)) (ν.prod ν) ∧ (∫ z,‖F z‖^(n*2) ∂ν.prod ν)≤M := by
  obtain ⟨r,M,hr,hM,H⟩ := exists_eventually_integral_pow_crossoverArcCenterMarkedRegularReferenceValue_both_laws_le
    l k hl hk hRatio w a g hg hB ha hn
  refine ⟨r,M,hr,hM,?_⟩
  intro ρ hρ
  filter_upwards [H ρ hρ] with j hj m
  let W := (k j+1:ℝ)
  let U := crossoverArcCenterMarkedRegularReferenceValue ρ (k j) W w m (a j) (g j)
  let T := crossoverArcGaussianCompanionCoordinates (l:=l j) W
  have hT := measurePreserving_crossoverArcGaussianCompanionCoordinates (show 2≤l j+1 by have := hl j; omega)
    (show 0<W by unfold W; positivity)
  have hU : Measurable U := (measurable_crossoverArcCenterMarkedReferenceValue (hl j) _ _ _ _ _ _).indicator
    (measurableSet_crossoverArcCenterRegularReferenceChart _ _ _)
  have hm := (hU.norm.pow_const (n*2)).aestronglyMeasurable
    (μ:=crossoverArcCenterTangentLaw (l j) W)
  obtain ⟨hI,hBnd⟩ := (hj m).2
  let ν := crossoverGaussianBlockLaw (l j+1)
  have hm' : AEStronglyMeasurable (fun z ↦ ‖U z‖^(n*2)) ((ν.prod ν).map T) := hT.map_eq.symm ▸ hm
  refine ⟨(integrable_map_measure hm' hT.measurable.aemeasurable).mp (hT.map_eq.symm ▸ hI),?_⟩
  change (∫ x,‖U (T x)‖^(n*2) ∂ν.prod ν)≤M
  rw [← integral_map hT.measurable.aemeasurable hm',hT.map_eq]
  exact hBnd

end NHBandPoisson
