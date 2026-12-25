module

public import NHBandPoisson.CrossoverCenterPhysicalResponseFields
public import NHBandPoisson.GinibreRingClosedFrameEnergy
public import NHBandPoisson.BoxIntervalTailGeometry

/-! Small physical and compact increments imply the zero-mode contraction
for the ambient block and the incoming columns of the same border. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem norm_ginibreFramePhysicalPrefix_step_le (x : X[l])
    (hSmall : ∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/8)
    (i : J[l]) :
    let h := ginibreFramePhysicalPrefix x
    ‖h (finRotate (l+1) i)-h i‖≤
      ‖h i‖*(4*ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)) := by
  intro h
  have hStep : h (finRotate (l+1) i)-h i=h i*(ginibrePhysicalFrameForward x i-1) := by
    unfold ginibrePhysicalFrameForward
    change _=h i*((h i)⁻¹*h (finRotate (l+1) i)-1)
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (ginibreFramePhysicalPrefix_isUnit_det x i),Matrix.one_mul]
  rw [hStep]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (ginibreRingClosedFrame_local_size x hSmall i).2 (norm_nonneg _))

set_option maxHeartbeats 4200000 in
theorem tendsto_crossoverPhysicalFlatResponses_of_small_steps
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U)
    (a : ℕ→ℂ) (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    {δ K : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hK : 0≤K)
    (D₀ B₀ : M) (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hTube : ∀ᶠ n in atTop,∀ i,‖ginibreFramePhysicalPrefix (x n) i‖≤K ∧
      ‖(ginibreFramePhysicalPrefix (x n) i)⁻¹‖≤K)
    (hPositive : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n)
    (hCompact : ∀ᶠ n in atTop,∀ i,‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    let L n := (l n+1:ℝ)
    let σ n := (Real.sqrt (L n*W n))⁻¹
    let h n := ginibreFramePhysicalPrefix (x n)
    let C n := crossoverPhysicalGaugedResidual (y n)
      (ginibreRingCausalAmplitudeResidual
        (ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (h n))
        ((σ n:ℂ) • B₀) D₀ (σ n))
    let V n := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary (y n))).val*
      crossoverPhysicalRawNormals (x n)
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) (a n)
    let S₀ n := crossoverPhysicalZeroMode (l:=l n) (k:=k) ((1-‖a n‖^2:ℝ):ℂ)
    Tendsto (fun n ↦ ginibreComplexFrobeniusSq ((F₀ n)⁻¹*C n-S₀ n*C n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ crossoverRectangularFrobeniusSq ((F₀ n)⁻¹*V n-S₀ n*V n)) atTop (𝓝 0) := by
  intro L σ h C V F₀ S₀
  let T := crossoverTensorSource D₀ B₀
  let E := max K (K^2*‖T‖)
  let A := 4*K+1
  let D := (((K^2+K^3)*‖T‖)+(K*‖T‖))+(K^2+K)+1
  have hE : 0≤E := hK.trans (le_max_left _ _)
  have hA : 0≤A := by dsimp [A]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hCoefficients := hTube.mono fun n hH i j ↦
    crossoverPhysicalFrameResponse_bounds (h n) (y n) T hK hH i j
  have hMod (m : ℕ) (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n in atTop,∀ i j t : J[l n],cyclicBlockDistance i t≤m →
        ‖crossoverPhysicalCausalTopFrame (h n t)-crossoverPhysicalCausalTopFrame (h n i)‖≤ε ∧
        ‖crossoverPhysicalCausalBottomFrame (h n t) (y n t)-
          crossoverPhysicalCausalBottomFrame (h n i) (y n i)‖≤ε ∧
        ‖crossoverPhysicalOrderedCausalUpper (h n) T t j-
          crossoverPhysicalOrderedCausalUpper (h n) T i j‖≤ε ∧
        ‖crossoverPhysicalOrderedCausalLower (h n) (y n) T t j-
          crossoverPhysicalOrderedCausalLower (h n) (y n) T i j‖≤ε := by
    have hScaled : Tendsto (fun n ↦ D*(A*s n*(m:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using ((hs.const_mul A).mul_const (m:ℝ)).const_mul D
    have hSmall := ((tendsto_order.1 hs).2 (1/8) (by norm_num)).mono fun n hn ↦ hn.le
    have hError := ((tendsto_order.1 hScaled).2 ε hε).mono fun n hn ↦ hn.le
    filter_upwards [hTube,hPositive,hCompact,hSmall,hError] with n hH hp hy hsm he
    intro i j t hit
    let e := A*s n*(m:ℝ)
    have h₀ : 0≤e := mul_nonneg (mul_nonneg hA (hs₀ n)) (Nat.cast_nonneg m)
    have hStep : ∀ i,‖h n (finRotate (l n+1) i)-h n i‖≤A*s n := by
      intro i
      have hb := norm_ginibreFramePhysicalPrefix_step_le (x n)
        (fun j ↦ (hp j).trans hsm) i
      refine hb.trans ?_
      calc
        _ ≤ K*(4*s n) := mul_le_mul (hH i).1 (mul_le_mul_of_nonneg_left (hp i) (by norm_num))
          (mul_nonneg (by norm_num) (ginibreFrameCoordinateSize_nonneg _)) hK
        _ = (4*K)*s n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (hs₀ n)
    have hYStep : ∀ i,‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤A*s n :=
      fun i ↦ (hy i).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤A by dsimp [A]; linarith) (hs₀ n))
    have hDist : (cyclicBlockDistance t i:ℝ)≤m := by
      rw [cyclicBlockDistance_comm t i]
      exact_mod_cast hit
    have hh : ‖h n t-h n i‖≤e :=
      (norm_sub_le_cyclicBlockDistance_mul_of_neighbor (h n) _ hStep t i).trans
        (mul_le_mul_of_nonneg_left hDist (mul_nonneg hA (hs₀ n)))
    have hhY : ‖(y n t).val-(y n i).val‖≤e :=
      (norm_sub_le_cyclicBlockDistance_mul_of_neighbor (fun i ↦ (y n i).val) _ hYStep t i).trans
        (mul_le_mul_of_nonneg_left hDist (mul_nonneg hA (hs₀ n)))
    obtain ⟨hTop,hBottom,hUp,hLow⟩ := crossoverPhysicalFrameResponse_row_difference
      (h n) (y n) T hK h₀ hH (ginibreFramePhysicalPrefix_isUnit_det (x n)) t i j hh hhY
    have hMul (c : ℝ) (hc : c≤D) : c*e≤ε :=
      (mul_le_mul_of_nonneg_right hc h₀).trans he
    have hOne : 1≤D := by
      dsimp [D]
      exact le_add_of_nonneg_left (by positivity)
    have hErr : e≤ε := by simpa only [one_mul] using hMul 1 hOne
    refine ⟨hTop.trans hErr,hBottom.trans (hMul _ ?_),hUp.trans (hMul _ ?_),hLow.trans (hMul _ ?_)⟩
    all_goals
      dsimp [D]
      linarith only [show 0≤(K^2+K^3)*‖T‖ by positivity,
        show 0≤K*‖T‖ by positivity, show 0≤K^2+K by positivity]
  constructor
  · apply tendsto_crossoverPhysicalAmbientFlatResponse l hl hSize x y a W hW hTime hδ ha hE D₀ B₀
    · filter_upwards [hCoefficients] with n hn
      intro i j p q
      exact ⟨((norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i j).2.2.1).trans (le_max_right _ _),
        ((norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i j).2.2.2).trans (le_max_right _ _)⟩
    · intro m ε hε
      filter_upwards [hMod m ε hε] with n hn
      intro i j t p q hit
      have hLag : cyclicBlockDistance i t≤m := by
        rw [cyclicBlockDistance_eq_min_open]
        exact (min_le_left _ _).trans hit
      exact ⟨(norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i j t hLag).2.2.1,
        (norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i j t hLag).2.2.2⟩
  · apply tendsto_crossoverPhysicalIncomingFlatResponse l hl hSize x y a hδ ha hE
    · filter_upwards [hCoefficients] with n hn
      intro i p q
      exact ⟨((norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i i).1).trans (le_max_left _ _),
        ((norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i i).2.1).trans (le_max_left _ _)⟩
    · intro m ε hε
      filter_upwards [hMod m ε hε] with n hn
      intro i j p q hij
      exact ⟨(norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i j j hij).1,
        (norm_entry_le_ginibreL2OperatorNorm _ p q).trans (hn i j j hij).2.1⟩

end NHBandPoisson
