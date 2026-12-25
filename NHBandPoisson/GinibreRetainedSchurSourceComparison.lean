module

public import NHBandPoisson.GinibreRetainedSchurSourceError

/-! Apply the integrated source comparison to the actual normalized
special determinant and the grade-zero scalar on the retained chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "V" => Matrix (J×F) F ℂ
local notation "C" => Matrix (J×F) (Fin ((k+1)*l)) ℂ
local notation "B" => FlagLowerEntry (k+1)

theorem continuous_ginibreRingSpecialRadialFactor_source (z : F → ℂ) (Q : V) (P : C)
    (R : J → M) (Y : J → U) :
    Continuous (fun A : M ↦ ginibreRingSpecialRadialFactor z A Q P R Y) := by
  unfold ginibreRingSpecialRadialFactor ginibreProjectedFlagMean
  apply Continuous.matrix_det
  unfold ginibreFormalSpecialMatrix
  apply Continuous.matrix_fromBlocks
  · apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    simp only [Matrix.map_apply,RingHom.id_apply,Matrix.blockDiagonal_apply]
    split_ifs <;> fun_prop
  · exact continuous_const
  · exact continuous_const
  · apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    simp only [Matrix.map_apply,RingHom.id_apply,Matrix.blockDiagonal_apply]
    split_ifs <;> fun_prop

set_option maxHeartbeats 5000000 in
theorem lintegral_ginibreRetainedSchurSourceComparison_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X₀ : Ω → X) (hX : Measurable X₀)
    (a : ℂ) (z : F → ℂ) {W : ℝ} (hW : 0<W) (ha : ‖a‖≤1)
    (S : Ω → J → M) (Y : Ω → J → U) (Q : Ω → V) (P : Ω → C)
    {ε : ℝ} (hε₀ : 0≤ε) (hε : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*ε≤1/160)
    (hXClip : ∀ᵐ x ∂ν, X₀ x∈ginibreFrameClippingBox ε)
    {p s : ℝ≥0∞} :
    let r := Real.exp (-((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2)
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card B)
    let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (F×F))
    let R (x : Ω) (i : J) := S x i-ginibreRingRadialShift z (Y x) i
    let T (t : B → ℂ) := schurFlagUpperOfSpectral (fun i ↦ z i-a) t
    let Z (x : Ω) := ((ginibreRingPhysicalGradeZeroIntegral a (X₀ x) z W).toReal:ℂ)
    let D (x : Ω) := ginibreRingClosedScalarNormalized a z (X₀ x) (S x) (Y x)
    let e (x : Ω) := ginibreRingPhysicalSchurTriangularWeight (X₀ x) a z W
    let G (x : Ω) (t : B → ℂ) :=
      ginibreRingSpecialRadialFactor z (a • (1:M)+T t) (Q x) (P x) (R x) (Y x)/Δ
    Measurable D →
    (∫⁻ x, ENNReal.ofReal c*(∫⁻ t, ENNReal.ofReal (e x t*‖G x t-D x‖)) ∂ν)≤p →
    (∫⁻ x, ENNReal.ofReal ‖Z x*D x-(r:ℂ)‖ ∂ν)≤s →
    (∫⁻ x, ENNReal.ofReal ‖(c:ℂ)*(∫ t, (e x t:ℂ)*G x t)-(r:ℂ)‖ ∂ν)≤p+s := by
  intro r c Δ R T Z D e G hD hP hS
  have hM : ∀ x : Ω, Measurable (G x) := by
    intro x
    have hT : Continuous T := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
    exact (((continuous_ginibreRingSpecialRadialFactor_source z (Q x) (P x) (R x) (Y x)).comp
      (continuous_const.add hT)).div_const _).measurable
  obtain ⟨A,_,H⟩ := exists_ginibreRingPhysicalGradeZeroIntegral_envelope k
  have hZ : ∀ᵐ x ∂ν, ginibreRingPhysicalGradeZeroIntegral a (X₀ x) z W≠⊤ := by
    filter_upwards [hXClip] with x hx
    have hz := H (X₀ x) a z hW ha (fun i ↦
      (ginibreFrameCoordinateSize_le_clipping hε₀ (X₀ x) hx i).trans hε)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hz
  have h := lintegral_ginibreRetainedSchurSourceError_le ν X₀ hX a z hW D hD G
    (Filter.Eventually.of_forall hM) hZ r
  exact h.trans (add_le_add hP hS)

set_option maxHeartbeats 6600000 in
theorem exists_lintegral_ginibreRetainedSchurSource_flat_error_le
    {δ R₀ ζ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hζ : 0≤ζ) (k : ℕ) :
    ∃ (W₀ : ℕ) (ε₀ η : ℝ) (C₀ C₂ : ℝ≥0∞), 0<ε₀ ∧ 0<η ∧ C₀≠⊤ ∧ C₂≠⊤ ∧
      ∀ {l W : ℕ}, 3≤l+1 → W₀≤W → 0<W →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ → (l+1:ℝ)/W≤η →
        ∀ (a : ℂ) (z : Fin (k+1) → ℂ), ‖a‖≤1 →
        let z₀ := ((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2
        z₀≤R₀ →
        ∀ {A : Type} [MeasurableSpace A] (ν : Measure (Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ))
          (ω : Measure A) [SFinite ν] [SFinite ω], ν Set.univ≤1 → ω Set.univ≤1 →
          ∀ (w : A → ℝ≥0∞), Measurable w → ∀ {B₀ : ℝ≥0∞}, B₀≠⊤ →
          (∫⁻ v, (w v)^2 ∂ω)≤B₀ →
          let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
          let P := μ.prod (ν.prod (ω.withDensity w))
          let h := ENNReal.ofReal ((l+1:ℝ)/W)
          let Ω := (GinibreHermitianComponent (k+1) → RingIncrements (l+1)) ×
            (Fin (l+1) → Matrix (Fin (k+1)) (Fin (k+1)) ℂ) × A
          let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
          let Δ := (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card (Fin (k+1)×Fin (k+1)))
          ∀ (Y : Ω → Fin (l+1) → ComplexUnitary (Fin (k+1)))
            (Q : Ω → Matrix (Fin (l+1)×Fin (k+1)) (Fin (k+1)) ℂ)
            (Qperp : Ω → Matrix (Fin (l+1)×Fin (k+1)) (Fin ((k+1)*l)) ℂ),
          let R (x : Ω) i := x.2.1 i-ginibreRingRadialShift z (Y x) i
          let e (x : Ω) := ginibreRingPhysicalSchurTriangularWeight x.1 a z W
          let D (x : Ω) := ginibreRingClosedScalarNormalized a z x.1 x.2.1 (Y x)
          let G (x : Ω) (t : FlagLowerEntry (k+1) → ℂ) :=
            ginibreRingSpecialRadialFactor z (a • (1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ)+
              schurFlagUpperOfSpectral (fun i ↦ z i-a) t) (Q x) (Qperp x) (R x) (Y x)/Δ
          Measurable D → ∀ A₀ A₂ : ℝ≥0∞,
          (∫⁻ x, ENNReal.ofReal c*(∫⁻ t, ENNReal.ofReal (e x t*‖G x t-D x‖)) ∂P)≤A₀*h^(1/2:ℝ) →
          (∫⁻ x, ENNReal.ofReal (‖D x-1‖^2) ∂P)≤A₂*h →
          (∫⁻ x : Ω, ENNReal.ofReal ‖(c:ℂ)*(∫ t, (e x t:ℂ)*G x t)-(Real.exp (-z₀):ℂ)‖ ∂P)≤
            A₀*h^(1/2:ℝ)+B₀^(1/2:ℝ)*(ENNReal.ofReal ζ+C₀*h^(1/2:ℝ))+
              (B₀^(1/2:ℝ)*C₂)^(1/2:ℝ)*(A₂*h)^(1/2:ℝ) := by
  obtain ⟨W₀,ε₁,η,C₀,C₂,hε₁,hη,hC₀,hC₂,H⟩ := exists_ginibreRetainedGradeZeroError_le
    (R:=R₀) hδ hδ' hζ k
  let r := Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  let ε₂ := 1/(160*(1+r))
  have hr : 0≤r := Real.sqrt_nonneg _
  have hε₂ : 0<ε₂ := by unfold ε₂; positivity
  refine ⟨W₀,min ε₁ ε₂,η,C₀,C₂,lt_min hε₁ hε₂,hη,hC₀,hC₂,?_⟩
  intro l W hL hW₀ hW q ε hq hBulk hε hCut hRatio a z ha z₀ hz₀ A iA ν ω iν iω hν hω w hw B₀ hB₀ hw₂
    μ P h Ω c Δ Y Q Qperp R e D G hD A₀ A₂ hPos hScalar
  have hSmall : r*ε≤1/160 := by
    have he := (le_div_iff₀ (show 0<(160:ℝ)*(1+r) by positivity)).mp (hCut.trans (min_le_right _ _))
    nlinarith only [he,hε.le]
  have hZ := H hL hW₀ hW hq hBulk hε (hCut.trans (min_le_left _ _)) hRatio a z ha hz₀
    ν ω hν hω w hw hB₀ hw₂ D hD (A₂*h) hScalar
  have hωw : (ω.withDensity w) Set.univ≤B₀^(1/2:ℝ) :=
    (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hωw.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB₀))⟩
  have hClip : ∀ᵐ x : Ω ∂P, x.1∈ginibreFrameClippingBox ε :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_ginibreFrameClippingBox _))
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hFlat : Real.exp (-((l+1:ℝ)*W)*∑ j, ‖z j-a‖^2)=Real.exp (-z₀) := by
    congr 1
    unfold z₀
    ring
  have hBound := lintegral_ginibreRetainedSchurSourceComparison_le P Prod.fst measurable_fst a z hW' ha
    (fun x ↦ x.2.1) Y Q Qperp hε.le hSmall hClip (p:=A₀*h^(1/2:ℝ))
    (s:=B₀^(1/2:ℝ)*(ENNReal.ofReal ζ+C₀*h^(1/2:ℝ))+(B₀^(1/2:ℝ)*C₂)^(1/2:ℝ)*(A₂*h)^(1/2:ℝ))
    hD hPos (by rw [hFlat]; exact hZ)
  rw [hFlat,← add_assoc] at hBound
  exact hBound

end NHBandPoisson
