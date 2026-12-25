module

public import NHBandPoisson.CrossoverCenterPhysicalSourceVariation
public import NHBandPoisson.CrossoverSpatialPhysicalRegularChart
public import NHBandPoisson.CrossoverCenterOrdinaryAngularSource
public import NHBandPoisson.CrossoverSourcePositiveActualCost

/-! A bounded positive height and bounded microscopic source give a
dimension-independent bound on the regular physical border. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "P[" k "]" => F[k]×F[k]

set_option maxHeartbeats 5500000 in
theorem exists_norm_crossoverCenterPhysicalBorderDeterminant_le_on_regularChart
    (k : ℕ) {H A D₀ : ℝ} (hH : 0<H) (hA : 0≤A) :
    ∃ r B : ℝ, 0<r ∧ 0<B ∧ ∀ {l : ℕ}, 3≤l+1 →
      ∀ (x : X[k,l]) (Y : J[l]→G[k]) (R : J[l]→M[k]) (D T : M[k]) {W : ℝ},
      0<W → (l+1:ℝ)/W≤A → ‖D‖≤D₀ → ‖T‖≤D₀ →
      (∀ i, ‖ginibreFrameAnchoredPrefix x i‖≤H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r) →
      (∀ i, ‖R i-1‖≤r) →
      (∀ i, ‖(Y (finRotate (l+1) i)).val-(Y i).val‖≤r) →
      ‖crossoverCenterPhysicalBorderDeterminant x Y R W D T‖≤B := by
  obtain ⟨r,U,C,E,hr,hU,hC,hE,HChart⟩ := exists_crossoverSpatialPhysicalRegularChart k hH
  let V := max U D₀
  have hV : 0≤V := (by linarith only [hU] : 0≤U).trans (le_max_left _ _)
  let K :=
    (Fintype.card (P[k]⊕P[k]):ℝ)+(1+C^2)*(2*((Fintype.card P[k]:ℝ)*V)^2)*
      (Fintype.card P[k]:ℝ)+2*C^2*(A*((k+1:ℝ)^6*V^2*(V+V^3))^2)
  let B := Real.exp (K/2)
  refine ⟨r,B,hr,Real.exp_pos _,?_⟩
  intro l hL x Y R D T W hW hAspect hD hT hHeight hSteps hRad hAngle
  let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y 0
  let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let Z := crossoverCenterLiftedSourceResidual Q D T σ
  let F₀ := crossoverPhysicalGaugedBorderNormalized x Y G Z
  obtain ⟨hG,hInv,hLoc⟩ := HChart hL x R Y hr.le le_rfl hHeight hSteps hRad hAngle
  have hFrob : ginibreComplexFrobeniusSq F₀≤K := by
    have h := ginibreComplexFrobeniusSq_crossoverPhysicalSpatialBorder_le_on_regular_chart
      x Y G T D 0 hW hV hAspect hInv
      (fun i ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hD.trans (le_max_right U D₀))
      (fun i ↦ by simpa only [Pi.zero_apply,zero_smul,sub_zero] using hT.trans (le_max_right U D₀))
      (fun i ↦ (hLoc i).2.2.2.2.2.2.1.trans (le_max_left _ _))
      (fun i ↦ by rw [← ginibreRingAmplitudeActive_gram_eq_weighted_blockRows]; exact (hLoc i).2.2.2.1)
      (fun i ↦ by
        rw [← ginibreRingAmplitudeActive_gram_eq_weighted_blockRows]
        exact (hLoc i).2.2.2.2.2.2.2.1.trans (le_max_left _ _))
      (fun i ↦ (hLoc i).2.2.2.2.2.2.2.2.1.trans (le_max_left _ _))
      (fun i ↦ (hLoc i).2.2.2.2.2.2.2.2.2.1.trans (le_max_left _ _))
    simpa only [K,F₀,Z,crossoverCenterLiftedSourceResidual] using h
  have hTrace : F₀.trace.re≤0 := by
    have h := trace_crossoverPhysicalGaugedBorderNormalized_at_zero x Y
      (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Z hG
    change F₀.trace=_ at h
    rw [h,Complex.neg_re,Complex.natCast_re]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  rw [crossoverCenterPhysicalBorderDeterminant_eq_gaugedBorder]
  change ‖((2/3:ℂ)*1)^Fintype.card P[k] * (1+F₀).det‖≤B
  have hConst : ‖((2/3:ℂ)*1)^Fintype.card P[k]‖≤1 := by
    rw [mul_one,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    norm_num [norm_div]
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hConst).trans ?_
  exact (norm_det_one_add_le_exp_ginibreTraceFrobenius F₀).trans
    (Real.exp_le_exp.mpr (by linarith only [hTrace,hFrob]))

end NHBandPoisson
