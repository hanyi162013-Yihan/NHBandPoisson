module

public import NHBandPoisson.CrossoverSpatialDividedPrefactorBound
public import NHBandPoisson.CrossoverSpatialDividedResponse

/-! The divided response difference continues to vanish after the
centered finite coarea normalization, uniformly for bounded tests. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "G[" k "," l "]" => X[k,l] × (FlagLowerEntry (k+1) → ℂ)

set_option maxHeartbeats 9000000 in
theorem eventually_integrable_crossoverSpatialPinCoordinateWeight_uniform (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∀ᶠ n in atTop, ∀ (ξ : F[k] → ℂ) (a : J[l n] → ℂ),
      ‖Matrix.diagonal ξ‖ ≤ B → (∀ i, ‖a i‖ ≤ K) →
      Integrable (crossoverSpatialPinCoordinateWeight k (l n) (W n) ξ a)
        (crossoverSpatialPinProductMeasure k (l n) (W n)) := by
  classical
  let I (n : ℕ) (ξ : F[k] → ℂ) (a : J[l n] → ℂ) :=
    Integrable (crossoverSpatialPinCoordinateWeight k (l n) (W n) ξ a)
      (crossoverSpatialPinProductMeasure k (l n) (W n))
  let bad (n : ℕ) := ∃ (ξ : F[k] → ℂ) (a : J[l n] → ℂ),
    ‖Matrix.diagonal ξ‖ ≤ B ∧ (∀ i, ‖a i‖ ≤ K) ∧ ¬ I n ξ a
  have hPick (n : ℕ) : ∃ (ξ : F[k] → ℂ) (a : J[l n] → ℂ),
      ‖Matrix.diagonal ξ‖ ≤ B ∧ (∀ i, ‖a i‖ ≤ K) ∧ (bad n → ¬ I n ξ a) := by
    by_cases hn : bad n
    · obtain ⟨ξ,a,hξ,ha,hI⟩ := hn
      exact ⟨ξ,a,hξ,ha,fun _ ↦ hI⟩
    · refine ⟨0,0,?_,fun _ ↦ by simpa only [Pi.zero_apply,norm_zero] using hK,fun h ↦ (hn h).elim⟩
      have hz : Matrix.diagonal (0 : F[k] → ℂ) = 0 := by ext i j; simp
      rw [hz,norm_zero]
      exact hB
  choose ξ a hξ ha hFail using hPick
  have he := eventually_integrable_crossoverSpatialPinCoordinateWeight k hγ hK hB l W hl hW hWpos hRatio ξ a
    (Eventually.of_forall fun n ↦ ⟨hξ n,ha n⟩)
  filter_upwards [he] with n hn x b hx hb
  by_contra h
  exact hFail n ⟨x,b,hx,hb,h⟩ hn

theorem crossoverSpatialCenteredDividedPrefactor_nonneg (k l p : ℕ) :
    0 ≤ crossoverSpatialCenteredDividedPrefactor k l p := by
  unfold crossoverSpatialCenteredDividedPrefactor schurFlagReferenceVolumeFactor
  have hD := ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
    zero_lt_one le_rfl (by norm_num) l
  positivity

def crossoverSpatialCalibratedDividedResponseTest (k l p : ℕ) (ξ : F[k] → ℂ)
    (a : J[l] → ℂ) (f : G[k,l] → ℝ≥0∞) : ℝ :=
  let W := (k+1)+p
  let N := W*(l+1)
  (crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale (k+1) N) *
    (crossoverSpatialDividedResponseTest k l W ξ a f).toReal

theorem eventually_crossoverSpatialTrueTangentMass_ne_zero_ne_top
    (k : ℕ) (l W : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n, 0 < W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ)) :
    ∀ᶠ n in atTop, ginibreFrameTrueTangentMeasure k (l n) (W n) 0 Set.univ ≠ 0 ∧
      ginibreFrameTrueTangentMeasure k (l n) (W n) 0 Set.univ ≠ ⊤ := by
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  obtain ⟨b,hb,hL⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ ↦ 0) (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l W hl hWpos hWide hγ hRatio
  have hLo := hL.eventually_const_lt (ENNReal.ofReal_pos.mpr hb)
  have hHi := hL.eventually_lt_const (ENNReal.ofReal_lt_top : ENNReal.ofReal b < ⊤)
  exact hLo.and hHi |>.mono fun _ h ↦ ⟨h.1.ne',h.2.ne⟩

theorem inverse_power_mul_ginibreMicroscopicDividedScale (r : ℕ) {N : ℕ} (hN : 0 < N) :
    (N:ℝ)⁻¹^(r+ginibreTriangularDimension r) * ginibreMicroscopicDividedScale r N =
      (Real.pi^r*∏ j : Fin r, (j.val.factorial:ℝ))⁻¹ := by
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold ginibreMicroscopicDividedScale
  rw [inv_pow,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hN'),one_mul]

set_option maxHeartbeats 9500000 in
theorem eventually_crossoverSpatialCalibratedDividedResponseTest_abs_sub_le (k : ℕ)
    {γ K B : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (l p : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (ξ : F[k] → ℂ) (a : J[l n] → ℂ) (f : G[k,l n] → ℝ≥0∞),
      ‖Matrix.diagonal ξ‖ ≤ B → (∀ i, ‖a i‖ ≤ K) →
      Measurable f → (∀ v, f v ≤ A) →
      |crossoverSpatialCalibratedDividedResponseTest k (l n) (p n) ξ a f -
        crossoverSpatialCalibratedDividedResponseTest k (l n) (p n) ξ 0 f| ≤ ε := by
  let W n := (k+1)+p n
  let N n := W n*(l n+1)
  let S n := crossoverSpatialCenteredDividedPrefactor k (l n) (p n) /
    ginibreMicroscopicDividedScale (k+1) (N n)
  have hWp : ∀ n, 0 < W n := by intro n; unfold W; omega
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left (p n) (k+1)) hp
  have hS₀ (n : ℕ) : 0 ≤ S n :=
    div_nonneg (crossoverSpatialCenteredDividedPrefactor_nonneg _ _ _)
      (ginibreMicroscopicDividedScale_pos _ (Nat.mul_pos (hWp n) (Nat.succ_pos _))).le
  obtain ⟨M,hM,hS⟩ := eventually_crossoverSpatialCenteredDividedPrefactor_div_scale_le k l p hγ hl hp hRatio
  let η := ε/(M*(A.toReal+1))
  have hη : 0 < η := div_pos hε (mul_pos hM (by positivity))
  have hInt := eventually_integrable_crossoverSpatialPinCoordinateWeight_uniform k hγ hK hB l W hl hW hWp hRatio
  have hDiff := eventually_crossoverSpatialPinCoordinateDifference_norm_le_uniform k hγ hK hB l W hl hW hWp hRatio
    (ENNReal.ofReal_pos.mpr hη)
  filter_upwards [hInt,hDiff,hS] with n hn hdn hsn ξ a f hξ ha hf hBound
  have ha₀ : ∀ i : J[l n], ‖(0 : J[l n] → ℂ) i‖ ≤ K := by intro i; simpa only [Pi.zero_apply,norm_zero] using hK
  have hDiff' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdn ξ a hξ ha)
  rw [ENNReal.toReal_ofReal hη.le] at hDiff'
  have h := crossoverSpatialDividedResponseTest_toReal_abs_sub_le k (l n) (W n) ξ a 0 f hf hA hBound
    (hn ξ a hξ ha) (hn ξ 0 hξ ha₀)
  have hErr : |(crossoverSpatialDividedResponseTest k (l n) (W n) ξ a f).toReal -
      (crossoverSpatialDividedResponseTest k (l n) (W n) ξ 0 f).toReal| ≤ A.toReal*η := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    simpa only [crossoverSpatialPinCoordinateDifference, crossoverSpatialPinCoordinateWeight] using hDiff'
  unfold crossoverSpatialCalibratedDividedResponseTest
  change |S n * _ - S n * _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hS₀ n)]
  calc
    _ ≤ M*(A.toReal*η) := mul_le_mul hsn hErr (abs_nonneg _) hM.le
    _ ≤ M*((A.toReal+1)*η) := by gcongr; linarith
    _ = ε := by unfold η; field_simp [hM.ne',show A.toReal+1 ≠ 0 by positivity]

end NHBandPoisson
