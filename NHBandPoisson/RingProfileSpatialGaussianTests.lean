module

public import NHBandPoisson.CriticalRingSpatialLogEdgeTests
public import NHBandPoisson.RingProfileMicroscopicLogEnergy
public import NHBandPoisson.CriticalRingClippedProfileLogEdge

/-! Scaling the microscopic Gaussian by a profile produces a continuous
spatial test functional. Its empirical counterpart has a Lipschitz
bound controlled by the log-edge energy of the sample. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)
local notation "γ" => gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal

def ringSpatialMassTest (H : unitInterval × ℝ → ℝ) (w : Path) (p : unitInterval × ℝ) : ℝ :=
  H (p.1,w p.1*p.2)

theorem continuous_ringSpatialMassTest {H : unitInterval × ℝ → ℝ} (hH : Continuous H) (w : Path) :
    Continuous (ringSpatialMassTest H w) :=
  hH.comp (continuous_fst.prodMk ((w.continuous.comp continuous_fst).mul continuous_snd))

def ringGaussianMassTestMean {H : unitInterval × ℝ → ℝ} (hH : Continuous H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) (w : Path) : Path :=
  ⟨fun t ↦ ∫ z, ringSpatialMassTest H w (t,z) ∂γ,continuous_integral_spatialGaussianTest
    (continuous_ringSpatialMassTest hH w) (fun _ ↦ hB _)⟩

def ringSpatialGaussianMassLimit {H : unitInterval × ℝ → ℝ} (hH : Continuous H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) (w : Path) : ℝ :=
  unitIntervalPathMean (ringGaussianMassTestMean hH hB w)

def ringProfileSpatialMassLinearizationTest (k : ℕ) (W : ℝ) (H : unitInterval × ℝ → ℝ) (w f : Path) : ℝ :=
  ringSpatialLogEdgeAverage (L := k+1) W (ringSpatialMassTest H w) (fun i ↦ f (quadraticRingSiteTime i))

theorem measurable_ringProfileSpatialMassLinearizationTest (k : ℕ) (W : ℝ) {H : unitInterval × ℝ → ℝ}
    (hH : Measurable H) {w : Path → Path} (hw : Measurable w) :
    Measurable (fun f ↦ ringProfileSpatialMassLinearizationTest k W H (w f) f) := by
  unfold ringProfileSpatialMassLinearizationTest ringSpatialLogEdgeAverage
  refine (Finset.measurable_sum _ fun j _ ↦ ?_).const_mul _
  exact hH.comp (measurable_const.prodMk
    (((continuous_eval_const _).measurable.comp hw).mul (measurable_ringPathScaledLogEdge _ _ _)))

theorem abs_ringSpatialMassTest_sub_le {H : unitInterval × ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) (w v : Path) (t : unitInterval) (z : ℝ) :
    |ringSpatialMassTest H w (t,z)-ringSpatialMassTest H v (t,z)| ≤
      ((K:ℝ)*‖w-v‖)*(1+z^2) := by
  have h := hH.dist_le_mul (t,w t*z) (t,v t*z)
  rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,← sub_mul,abs_mul] at h
  have hA : |w t-v t| ≤ ‖w-v‖ := by
    simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using (w-v).norm_coe_le_norm t
  have hZ : |z| ≤ 1+z^2 := by nlinarith only [sq_nonneg (|z|-(1:ℝ)),sq_abs z]
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hA hZ (abs_nonneg _) (norm_nonneg _)) K.coe_nonneg).trans_eq (by ring))

theorem norm_ringGaussianMassTestMean_sub_le {H : unitInterval × ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) {B : ℝ} (hB : ∀ p, |H p| ≤ B) (w v : Path) :
    ‖ringGaussianMassTestMean hH.continuous hB w-ringGaussianMassTestMean hH.continuous hB v‖ ≤
      ((K:ℝ)*‖w-v‖)*(1+nearOriginRingMicroscopicVariance) := by
  let C := (K:ℝ)*‖w-v‖
  have hC : 0 ≤ C := mul_nonneg K.coe_nonneg (norm_nonneg _)
  apply (ContinuousMap.norm_le _
    (mul_nonneg hC (by positivity [nearOriginRingMicroscopicVariance_pos]))).mpr
  intro t
  let g (p : Path) (x : ℝ) := ringSpatialMassTest H p (t,x)
  have hI (p : Path) : Integrable (g p) γ :=
    integrable_of_measurable_abs_le ((continuous_ringSpatialMassTest hH.continuous p).measurable.comp
      (measurable_const.prodMk measurable_id)) (fun _ ↦ hB _)
  have hSq : Integrable (fun z : ℝ ↦ z^2) γ :=
    integrable_pow_of_memLp_four (memLp_id_gaussianReal 4) (by decide : (2:ℕ) ≤ 4)
  have hInt : (∫ z, z^2 ∂γ) = nearOriginRingMicroscopicVariance := by
    rw [integral_sq_gaussianReal_zero,Real.coe_toNNReal _ nearOriginRingMicroscopicVariance_pos.le]
  change ‖(∫ z, g w z ∂γ)-(∫ z, g v z ∂γ)‖ ≤ _
  rw [← integral_sub (hI w) (hI v)]
  calc
    _ ≤ ∫ z, C*(1+z^2) ∂γ :=
      norm_integral_le_of_norm_le ((integrable_const (1:ℝ)).add hSq |>.const_mul _) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ringSpatialMassTest_sub_le hH w v t z)
    _ = _ := by
      rw [integral_const_mul,integral_add (integrable_const _) hSq,integral_const,probReal_univ,one_smul,hInt]

theorem abs_ringSpatialGaussianMassLimit_sub_le {H : unitInterval × ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) {B : ℝ} (hB : ∀ p, |H p| ≤ B) (w v : Path) :
    |ringSpatialGaussianMassLimit hH.continuous hB w-ringSpatialGaussianMassLimit hH.continuous hB v| ≤
      ((K:ℝ)*‖w-v‖)*(1+nearOriginRingMicroscopicVariance) :=
  (abs_unitIntervalPathMean_sub_le _ _).trans (norm_ringGaussianMassTestMean_sub_le hH hB w v)

theorem continuous_ringSpatialGaussianMassLimit {H : unitInterval × ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) {B : ℝ} (hB : ∀ p, |H p| ≤ B) :
    Continuous (ringSpatialGaussianMassLimit hH.continuous hB) := by
  let D := (K:ℝ)*(1+nearOriginRingMicroscopicVariance)
  have hD : 0 ≤ D := mul_nonneg K.coe_nonneg (by positivity [nearOriginRingMicroscopicVariance_pos])
  apply (LipschitzWith.of_dist_le_mul (K := D.toNNReal) ?_).continuous
  intro w v
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ hD]
  exact (abs_ringSpatialGaussianMassLimit_sub_le hH hB w v).trans_eq (by dsimp [D]; ring)

theorem abs_ringProfileSpatialMassLinearizationTest_sub_le (k : ℕ) (W : ℝ)
    {H : unitInterval × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) (w v f : Path) :
    |ringProfileSpatialMassLinearizationTest k W H w f-ringProfileSpatialMassLinearizationTest k W H v f| ≤
      ((K:ℝ)*‖w-v‖)*(1+ringProfileSpatialLogEnergy k W 1 f) := by
  let L := k+1
  let Z (j : Fin L) := ringPathScaledLogEdge k W j f
  have hL : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hN : 0 ≤ ((L:ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  let C := (K:ℝ)*‖w-v‖
  unfold ringProfileSpatialMassLinearizationTest ringSpatialLogEdgeAverage
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hN]
  change ((L:ℝ)⁻¹)*|∑ j : Fin L, (ringSpatialMassTest H w (quadraticRingSiteTime j,Z j)-
       ringSpatialMassTest H v (quadraticRingSiteTime j,Z j))| ≤ _
  calc
    _ ≤ ((L:ℝ)⁻¹)*(∑ j : Fin L, C*(1+(Z j)^2)) := by
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ abs_ringSpatialMassTest_sub_le hH w v (quadraticRingSiteTime j) (Z j))) hN
    _ = _ := by
      unfold ringProfileSpatialLogEnergy ringScaledLogEdgeWeightedAverage
      simp only [ContinuousMap.one_apply,one_mul,← Finset.mul_sum,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change ((L:ℝ)⁻¹)*(C*((L:ℝ)*1+∑ j, (Z j)^2)) =
        C*(1+((L:ℝ)⁻¹)*(∑ j, (Z j)^2))
      field_simp [hL]

end NHBandPoisson
