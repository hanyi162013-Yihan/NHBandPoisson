module

public import NHBandPoisson.CrossoverPositiveFrameUnitary
public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import NHBandPoisson.GinibreFrameTangentNormalization

/-! A single decrease of the matrix width absorbs an exponential moment
of the exact unmarked frame action. The free Gaussian partition changes
by a bounded factor at positive critical aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped MatrixOrder Topology ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "V" => (Fin l → HermitianMatrixCoordinates (k+1))
local notation "H" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem ginibreCyclicFrameAction_normalize (A : J → M) (hA : ∀ i, (A i).PosDef) :
    ginibreCyclicFrameAction (ginibreNormalizeSchurMassField A) = ginibreCyclicFrameAction A := by
  have h : (∑ i,A i).PosDef := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hA i)
  obtain ⟨T,hT,hTT⟩ := exists_posDef_squareRoot h
  have hroot : CFC.sqrt (∑ i,A i) = T := by rw [← hTT,CFC.sqrt_mul_self T hT.posSemidef.nonneg]
  have he : ginibreNormalizeSchurMassField A = fun i ↦ T⁻¹*A i*(T⁻¹)ᴴ := by
    funext i
    simp only [ginibreNormalizeSchurMassField,hroot,hT.inv.isHermitian.eq]
  rw [he,ginibreCyclicFrameAction_congruence hT.inv A hA]

theorem ginibreFrameTangentFreePartition_le_succ_width (k l W : ℕ) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) :
    ginibreFrameTangentFreePartition k l q W ≤
      ENNReal.ofReal (Real.exp ((k:ℝ)^2/2 * ((l:ℝ)/W))) *
        ginibreFrameTangentFreePartition k l q ((W+1:ℕ):ℝ) := by
  let G (w : ℕ) := ginibreFlatPositiveFrameGaussianVolume k (l+1) w
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  have hw' : 0 < W+1 := Nat.succ_pos _
  have hG {w : ℕ} (h : 0<w) : 0 < G w := ginibreFlatPositiveFrameGaussianVolume_pos k (Nat.succ_pos _) h
  have hlog : Real.log (((W:ℝ)+1)/W) ≤ (W:ℝ)⁻¹ := by
    exact (Real.log_le_sub_one_of_pos (div_pos (by positivity) hw)).trans_eq (by field_simp; ring)
  have hdiff : Real.log (G W) - Real.log (G (W+1)) =
      ((k:ℝ)^2/2 * l)*Real.log (((W:ℝ)+1)/W) := by
    rw [show Real.log (G W) = _ from log_ginibreFlatPositiveFrameGaussianVolume k (Nat.succ_pos _) hW,
      show Real.log (G (W+1)) = _ from log_ginibreFlatPositiveFrameGaussianVolume k (Nat.succ_pos _) hw',
      Real.log_div (by positivity) hw.ne']
    simp only [ginibreFlatPositiveFrameGaussianLog,Nat.cast_add,Nat.cast_one]
    ring
  let c := (k:ℝ)^2/2 * ((l:ℝ)/W)
  have hcmp : G W ≤ Real.exp c * G (W+1) := by
    apply (Real.log_le_log_iff (hG hW) (mul_pos (Real.exp_pos _) (hG hw'))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (hG hw').ne',Real.log_exp,← sub_le_iff_le_add,hdiff]
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq ?_
    unfold c
    ring
  rw [ginibreFrameTangentFreePartition_eq_fourierNormalization k l W hq hδ hδ' hBulk hW,
    ginibreFrameTangentFreePartition_eq_fourierNormalization k l (W+1) hq hδ hδ' hBulk hw',
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hcmp (by positivity)).trans_eq (mul_assoc _ _ _)

def crossoverPositivePhysicalFrameAction (x : H) : ℝ :=
  ginibreCyclicFrameAction (anchoredConeField (ginibreFrameClosedAnchoredReadout x))

theorem measurable_crossoverPositivePhysicalFrameAction :
    Measurable (crossoverPositivePhysicalFrameAction (k:=k) (l:=l)) :=
  (measurable_ginibreCyclicFrameAction (k+1) l).comp
    (measurable_anchoredSchurConeField.comp measurable_ginibreFrameClosedAnchoredReadout)

theorem crossoverPositivePhysicalFrameAction_nonneg (x : H) : 0 ≤ crossoverPositivePhysicalFrameAction x := by
  unfold crossoverPositivePhysicalFrameAction ginibreCyclicFrameAction
  apply frameMassAction_threePoint_nonneg
  intro i
  rw [ginibreFrameClosedAnchoredReadout_gram x i]
  exact Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_of_isUnit (ginibreFrameActualTangentPrefix x i).isUnit)

private theorem cone_mass (W : ℕ) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) :
    ginibrePositiveFrameConeLaw k l W q univ =
      ginibreFrameTangentFreePartition (k+1) l q W * ginibreFrameTrueTangentMeasure k l W q univ := by
  rw [ginibrePositiveFrameConeLaw_eq_tangent_map W hq hδ hδ' hBulk hW,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply measurable_ginibreFrameClosedAnchoredReadout MeasurableSet.univ,preimage_univ]

theorem lintegral_exp_crossoverPositivePhysicalFrameAction_succ_width
    (W : ℕ) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) :
    let m (w : ℕ) := ginibreFrameTrueTangentMeasure k l w q univ
    (∫⁻ x, ENNReal.ofReal (Real.exp (δ*crossoverPositivePhysicalFrameAction x))
      ∂ginibreFrameNormalizedTrueTangentMeasure k l (W+1) q) ≤
      ENNReal.ofReal (Real.exp ((k+1:ℝ)^2/2*((l:ℝ)/W))) * (m (W+1))⁻¹ * m W := by
  intro m
  let G (y : V) := ginibreCyclicFrameAction (anchoredConeField y)
  let f (y : V) := ENNReal.ofReal (Real.exp (δ*G y))
  let Z (w : ℕ) : ℝ≥0∞ := ginibreFrameTangentFreePartition (k+1) l q w
  let ρ w := ginibrePositiveFrameConeLaw k l w q
  let μ := ginibreFrameNormalizedTrueTangentMeasure k l (W+1) q
  let c := ENNReal.ofReal (Real.exp ((k+1:ℝ)^2/2*((l:ℝ)/W)))
  have hf : Measurable f := (((measurable_ginibreCyclicFrameAction _ _).comp measurable_anchoredSchurConeField).const_mul δ).exp.ennreal_ofReal
  let w (n : ℕ) := ginibrePositiveFrameConeWeight n q ∘ (anchoredConeField (n:=l) (k:=k+1))
  let ν := Measure.pi (fun _ : Fin l ↦ hermitianConeMeasure (k+1))
  have hρ : (∫⁻ y, f y ∂ρ (W+1)) ≤ ρ W univ := by
    change (∫⁻ y, f y ∂ν.withDensity (w (W+1))) ≤ (ν.withDensity (w W)) univ
    rw [lintegral_withDensity_eq_lintegral_mul ν ((measurable_ginibrePositiveFrameConeWeight _ q).comp
      measurable_anchoredSchurConeField) hf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lintegral_mono_ae
    filter_upwards [ae_hermitianConeMeasure_pi_posDef l (k+1)] with y hy
    let A := anchoredConeField y
    let S := frameMassThreePointAverage (finRotate (l+1)) A
    have hA (i : J) : (A i).PosDef := Fin.cases Matrix.PosDef.one (fun j ↦ hy j) i
    have hn : 0 ≤ G y := frameMassAction_threePoint_nonneg _ A hA
    have h := frameMassMarkedAction_lower_bound A S hA (frameMassThreePointAverage_posDef _ A hA) hq
    have hgap : δ*G y ≤ frameMassMarkedAction A S q :=
      (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1-q) hn).trans h
    change ENNReal.ofReal (Real.exp (-((W+1:ℕ):ℝ)*frameMassMarkedAction A S q)) *
      ENNReal.ofReal (Real.exp (δ*G y)) ≤ ENNReal.ofReal (Real.exp (-(W:ℝ)*frameMassMarkedAction A S q))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),Real.exp_le_exp]
    push_cast
    linarith only [hgap]
  have hZw : Z W ≤ c*Z (W+1) := by
    simpa only [Nat.cast_add,Nat.cast_one,Z,c] using
      ginibreFrameTangentFreePartition_le_succ_width (k+1) l W hq hδ hδ' hBulk hW
  obtain ⟨h₀,h₁,_⟩ := ginibreFrameTangentFreeDensity (k:=k+1) (n:=l) (W:=((W+1:ℕ):ℝ))
    hq hδ hδ' hBulk (by exact_mod_cast Nat.succ_pos W)
  have hmass (j : ℕ) (hj : 0<j) : ρ j univ = Z j*m j := cone_mass j hq hδ hδ' hBulk hj
  have hN : (ρ (W+1) univ)⁻¹ • ρ (W+1) = μ.map ginibreFrameClosedAnchoredReadout :=
    ginibrePositiveFrameConeLaw_normalized_eq_tangent_map (W+1) hq hδ hδ' hBulk (Nat.succ_pos W)
  change (∫⁻ x, f (ginibreFrameClosedAnchoredReadout x) ∂μ) ≤ _
  rw [← lintegral_map hf measurable_ginibreFrameClosedAnchoredReadout,← hN,lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul' le_rfl hρ).trans ?_
  rw [hmass _ (Nat.succ_pos _),hmass _ hW,ENNReal.mul_inv (Or.inl h₀) (Or.inl h₁)]
  calc
    _ ≤ (Z (W+1))⁻¹*(m (W+1))⁻¹*(c*Z (W+1)*m W) := mul_le_mul' le_rfl (mul_le_mul' hZw le_rfl)
    _ = (Z (W+1))⁻¹*Z (W+1)*(c*(m (W+1))⁻¹*m W) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel h₀ h₁,one_mul]

end NHBandPoisson
