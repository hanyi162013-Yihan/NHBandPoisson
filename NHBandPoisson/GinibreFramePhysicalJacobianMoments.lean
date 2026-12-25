module

public import NHBandPoisson.GinibreFrameTensorNormalization
public import NHBandPoisson.GinibreFrameRetainedMomentTransfer
public import NHBandPoisson.GinibreFramePrefixRankAdvance

/-! Every fixed moment of the physical Jacobian error is at the square-root
scale under the true retained frame measure. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

open GinibreFrameBulkParameters

theorem uniformPowerIntegralBounds_ginibreFramePhysicalJacobian
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (hk : 0<k) :
    UniformPowerIntegralBounds (tangentLaw (δ:=δ) k)
      (fun p x ↦ ‖ginibreFramePhysicalJacobian x-1‖/p.scale) := by
  obtain ⟨C,hC,hBound⟩ := exists_norm_ginibreFramePhysicalJacobian_sub_one_le k hk
  let X (p : GinibreFrameBulkParameters δ) (x : TangentSamples k p) :=
    (k:ℝ)*ginibreFrameNormalizedPrefixDeviation p x
  have hX : UniformPowerIntegralBounds (tangentLaw k) X :=
    (UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) k) (k:ℝ)).mul
      (uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation hδ hδ' k)
  have hPoly := ((UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) k) C).mul hX).mul
    (((UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) k) 1).add hX).pow (4*k))
  apply hPoly.mono (fun p ↦ (measurable_ginibreFramePhysicalJacobian.sub_const 1).norm.div_const p.scale)
  intro p x
  have hx : 0≤X p x := mul_nonneg (Nat.cast_nonneg _) (ginibreFrameNormalizedPrefixDeviation_nonneg p x)
  have hEq : (k:ℝ)*ginibreFrameActualPrefixDeviation x=p.scale*X p x := by
    unfold X ginibreFrameNormalizedPrefixDeviation
    field_simp [p.scale_pos.ne']
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) p.scale_pos.le),abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ p.scale_pos).mpr
  have h := hBound x
  dsimp only at h
  rw [hEq] at h
  refine h.trans ?_
  calc
    _ ≤ C*(p.scale*X p x)*(1+X p x)^(4*k) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (mul_nonneg p.scale_pos.le hx))
      apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg p.scale_pos.le hx)) _
      exact add_le_add le_rfl (mul_le_of_le_one_left hx p.scale_le_one)
    _ = _ := by ring

private theorem norm_ginibreComplexPow_sub_one_le (z : ℂ) (r : ℕ) {b : ℝ}
    (hb : 1≤b) (hz : ‖z‖≤b) : ‖z^r-1‖≤(r:ℝ)*‖z-1‖*b^r := by
  rw [← geom_sum_mul, norm_mul]
  have hb₀ := zero_le_one.trans hb
  have h : ‖∑ j ∈ Finset.range r, z^j‖≤(r:ℝ)*b^r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range r, b^r := Finset.sum_le_sum fun j hj ↦ by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
          (pow_le_pow_right₀ hb ((Finset.mem_range.mp hj).le))
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

theorem uniformPowerIntegralBounds_ginibreFramePhysicalJacobian_pow
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (hk : 0<k) (r : ℕ) :
    UniformPowerIntegralBounds (tangentLaw (δ:=δ) k)
      (fun p x ↦ ‖(ginibreFramePhysicalJacobian x)^r-1‖/p.scale) := by
  let X (p : GinibreFrameBulkParameters δ) (x : TangentSamples k p) :=
    ‖ginibreFramePhysicalJacobian x-1‖/p.scale
  have hX : UniformPowerIntegralBounds (tangentLaw k) X :=
    uniformPowerIntegralBounds_ginibreFramePhysicalJacobian hδ hδ' k hk
  have hPoly := ((UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) k) (r:ℝ)).mul hX).mul
    (((UniformPowerIntegralBounds.const (μ:=tangentLaw (δ:=δ) k) 1).add hX).pow r)
  apply hPoly.mono (fun p ↦ ((measurable_ginibreFramePhysicalJacobian.pow_const r).sub_const 1).norm.div_const p.scale)
  intro p x
  let z := ginibreFramePhysicalJacobian x
  have hx : 0≤X p x := div_nonneg (norm_nonneg _) p.scale_pos.le
  have hN : ‖z-1‖=p.scale*X p x := by
    unfold X z
    field_simp [p.scale_pos.ne']
  have hz : ‖z‖≤1+X p x := by
    calc
      _ = ‖1+(z-1)‖ := by congr 1; ring
      _ ≤ 1+‖z-1‖ := (norm_add_le _ _).trans_eq (by rw [norm_one])
      _ ≤ _ := by rw [hN]; exact add_le_add le_rfl (mul_le_of_le_one_left hx p.scale_le_one)
  have hb : 1≤1+X p x := by linarith only [hx]
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) p.scale_pos.le),abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ p.scale_pos).mpr
  change ‖z^r-1‖≤(r:ℝ)*X p x*(1+X p x)^r*p.scale
  exact (norm_ginibreComplexPow_sub_one_le z r hb hz).trans_eq (by rw [hN]; ring)

theorem exists_ginibreFrameRetained_scaled_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (k : ℕ) (G : ∀ n, (GinibreHermitianComponent (k+1) → RingIncrements (n+1)) → ℝ)
    (hG : ∀ n, Measurable (G n))
    (hGauss : UniformPowerIntegralBounds (tangentLaw (δ:=δ) (k+1))
      (fun p x ↦ G p.sitesMinusOne x/p.scale)) (m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε, ENNReal.ofReal (|G n x|^m)
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
              C*ENNReal.ofReal ((Real.sqrt ((n+1:ℝ)/W))^m) := by
  obtain ⟨W₀,ε₀,η,A,hε,hη,hA,hTransfer⟩ := exists_ginibreFrameRetained_lintegral_le_gaussian k hδ hδ'
  obtain ⟨B,hB,hBound⟩ := hGauss.bound (m*2)
  refine ⟨W₀,ε₀,min η 1,A*B^(1/2:ℝ),hε,lt_min hη zero_lt_one,
    ENNReal.mul_ne_top hA (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB),?_⟩
  intro n W hL hW₀ hW q ε hq hBulk hε₀ hCut hh
  let p : GinibreFrameBulkParameters δ := ⟨n,q,W,hq,hBulk,by exact_mod_cast hW,hh.trans (min_le_right _ _)⟩
  let f (x : TangentSamples (k+1) p) := ENNReal.ofReal (|G n x/p.scale|^m)
  let R := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let ν := ginibreFrameNormalizedTrueTangentMeasure k n W q
  have hf : Measurable f := ((continuous_abs.measurable.comp ((hG n).div_const p.scale)).pow_const m).ennreal_ofReal
  have hF : (∫⁻ x, f x^2 ∂ginibrePositiveFrameTangentGaussian (k+1) n q W)≤B := by
    have hEq (x : TangentSamples (k+1) p) : f x^2=ENNReal.ofReal (|G n x/p.scale|^(m*2)) := by
      unfold f
      rw [← ENNReal.ofReal_pow (pow_nonneg (abs_nonneg _) _), ← pow_mul]
    simp only [hEq]
    exact hBound p
  have hInt : (∫⁻ x in R, f x ∂ν)≤A*B^(1/2:ℝ) :=
    (hTransfer hL hW₀ hW hq hBulk hε₀ hCut (hh.trans (min_le_left _ _)) hf).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hF (show (0:ℝ)≤1/2 by norm_num)))
  have hFac (x : TangentSamples (k+1) p) : ENNReal.ofReal (|G n x|^m)=ENNReal.ofReal (p.scale^m)*f x := by
    unfold f
    rw [← ENNReal.ofReal_mul (pow_nonneg p.scale_pos.le _), ← mul_pow,abs_div,
      abs_of_pos p.scale_pos,mul_div_cancel₀ _ p.scale_pos.ne']
  change (∫⁻ x in R, ENNReal.ofReal (|G n x|^m) ∂ν)≤_
  simp_rw [hFac]
  rw [lintegral_const_mul _ hf,mul_comm (ENNReal.ofReal (p.scale^m))]
  exact mul_le_mul' hInt le_rfl

theorem exists_ginibreFrameRetained_physicalJacobian_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (k m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
            ENNReal.ofReal (‖ginibreFramePhysicalJacobian x-1‖^m)
              ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
                C*ENNReal.ofReal ((Real.sqrt ((n+1:ℝ)/W))^m) := by
  simpa only [abs_of_nonneg (norm_nonneg _)] using exists_ginibreFrameRetained_scaled_moment hδ hδ' k
    (fun _ x ↦ ‖ginibreFramePhysicalJacobian x-1‖)
    (fun _ ↦ (measurable_ginibreFramePhysicalJacobian.sub_const 1).norm)
    (uniformPowerIntegralBounds_ginibreFramePhysicalJacobian hδ hδ' (k+1) (by omega)) m

theorem exists_ginibreFrameRetained_tensorJacobian_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (k m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
            ENNReal.ofReal (‖(ginibreCycleInverseMassMean n (ginibreFrameTensorPhysicalPrefix x)).det-1‖^m)
              ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
                C*ENNReal.ofReal ((Real.sqrt ((n+1:ℝ)/W))^m) := by
  simpa only [ginibreFrameTensorPhysicalPrefix_inverseMean_det,abs_of_nonneg (norm_nonneg _)] using
    exists_ginibreFrameRetained_scaled_moment hδ hδ' k
      (fun _ x ↦ ‖(ginibreFramePhysicalJacobian x)^(k+1)-1‖)
      (fun _ ↦ ((measurable_ginibreFramePhysicalJacobian.pow_const (k+1)).sub_const 1).norm)
      (uniformPowerIntegralBounds_ginibreFramePhysicalJacobian_pow hδ hδ' (k+1) (by omega) (k+1)) m

theorem exists_ginibreFrameRetained_prefixDeviation_moment {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (k m : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C≠⊤ ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (n+1:ℝ)/W≤η →
          (∫⁻ x in ginibreFrameClippingBox (k:=k) (n:=n) ε,
            ENNReal.ofReal ((ginibreFrameActualPrefixDeviation x)^m)
              ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤
                C*ENNReal.ofReal ((Real.sqrt ((n+1:ℝ)/W))^m) := by
  simpa only [abs_of_nonneg (ginibreFrameActualPrefixDeviation_nonneg _)] using
    exists_ginibreFrameRetained_scaled_moment hδ hδ' k (fun _ ↦ ginibreFrameActualPrefixDeviation)
    (fun _ ↦ measurable_ginibreFrameActualPrefixDeviation)
    (uniformPowerIntegralBounds_ginibreFrameNormalizedPrefixDeviation hδ hδ' (k+1)) m

end NHBandPoisson
