module

public import NHBandPoisson.PoissonDirectionRingLongRotation

/-! Conditional Haar averaging of the one-row marked count. Keeping the
single cofactor gives an estimate with no dependence on the number of blocks. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal

namespace NHBandPoisson.DirectionRing

variable {W n m : ℕ}

theorem rotated_matrix_law :
    MeasurePreserving (fun p : BandMatrix W n × Rotation W n ↦ unitaryBlockConjugation p.2 p.1)
      ((matrixLaw W n).prod (blockUnitaryHaar W n)) (matrixLaw W n) := by
  let G (p : BandMatrix W n × Rotation W n) := unitaryBlockConjugation p.2 p.1
  have hG : Measurable G := measurable_unitaryBlockConjugation_joint
  refine ⟨hG,?_⟩
  ext E hE
  rw [Measure.map_apply hG hE,Measure.prod_apply_symm (hG hE)]
  let μ := matrixLaw W n
  have hTerm (U : Rotation W n) : μ ((fun A ↦ (A,U)) ⁻¹' (G ⁻¹' E)) = μ E := by
    change μ ((unitaryBlockConjugation U) ⁻¹' E) = _
    exact (measurePreserving_unitaryBlockConjugation U).measure_preimage hE.nullMeasurableSet
  change (∫⁻ U, μ ((fun A ↦ (A,U)) ⁻¹' (G ⁻¹' E)) ∂blockUnitaryHaar W n) = μ E
  simp_rw [hTerm,lintegral_const,measure_univ,mul_one]

def shareTest (i : Site W n) (b : ℝ) (f : ℂ → ℝ≥0∞) (p : ℂ × BandMatrix W n) :=
  ENNReal.ofReal (Real.exp (b*W*probeMatrixShare i p.1 p.2)) * f p.1

theorem measurable_shareTest (i : Site W n) (b : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (shareTest i b f) := by
  have hv := (measurable_pinnedRowCandidate_joint i).comp
    (show Measurable (Prod.swap : ℂ × BandMatrix W n → BandMatrix W n × ℂ) from measurable_swap)
  have hs : Measurable (fun p : ℂ × BandMatrix W n ↦ probeMatrixShare i p.1 p.2) :=
    ((hv.eval (a:=i)).norm.pow_const 2).div ((continuous_blockMass _).measurable.comp hv)
  exact ((hs.const_mul (b*W)).exp.ennreal_ofReal).mul (hf.comp measurable_fst)

theorem row_rotation_average (hn : 4 ≤ n) (i : Site (m+2) n) (A : BandMatrix (m+2) n)
    (z : ℂ) (hA : (z,A) ∈ boxSpectralRegularSet (m+2) n)
    (hB : ∀ᵐ U ∂blockUnitaryHaar (m+2) n,
      (z, unitaryBlockConjugation U A) ∈ boxSpectralRegularSet (m+2) n)
    (f : ℂ → ℝ≥0∞) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c*((m+2:ℕ):ℝ) ≤ (m:ℝ)-b*((m+2:ℕ):ℝ)) :
    (∫⁻ U, rowMark i (unitaryBlockConjugation U A) z *
      shareTest i b f (z,unitaryBlockConjugation U A) ∂blockUnitaryHaar (m+2) n) ≤
    ENNReal.ofReal (2/c^2) * ∫⁻ U, rowMark i (unitaryBlockConjugation U A) z *
      shareTest i 0 f (z,unitaryBlockConjugation U A) ∂blockUnitaryHaar (m+2) n := by
  let W := m+2
  let v := pinnedRowCandidate A z i
  let u := leftPin A z i
  let ν := blockUnitaryHaar W n
  let G (U : Rotation W n) := ENNReal.ofReal (W*angularShare i u U)
  have hG : Measurable G := ((measurable_angularShare i u).const_mul _).ennreal_ofReal
  have he (t : ℝ) :
      (∫⁻ U, rowMark i (unitaryBlockConjugation U A) z *
        shareTest i t f (z,unitaryBlockConjugation U A) ∂ν) =
      (rowFactor i A z * f z) *
        ∫⁻ U,G U * ENNReal.ofReal (Real.exp (t*W*angularShare i v U)) ∂ν := by
    have hF : Measurable (fun U ↦ G U * ENNReal.ofReal (Real.exp (t*W*angularShare i v U))) :=
      hG.mul (((measurable_angularShare i v).const_mul (t*W)).exp.ennreal_ofReal)
    rw [← lintegral_const_mul _ hF]
    apply lintegral_congr_ae
    filter_upwards [hB] with U hU
    obtain ⟨h₁,h₂⟩ := rotated_row_data (by omega) hn i hA U hU
    simp only [shareTest,h₁,h₂,G,W,u,v]
    ac_rfl
  obtain ⟨hv,hu⟩ := pin_pos (by omega) hA i
  rw [he b,he 0]
  simp only [zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  rw [mul_left_comm (ENNReal.ofReal (2/c^2))]
  exact mul_le_mul' le_rfl (angularShare_pair i hv hu hb hc hGap)

theorem lintegral_rotation {F : BandMatrix W n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A, F A ∂matrixLaw W n) =
      ∫⁻ A, ∫⁻ U, F (unitaryBlockConjugation U A) ∂blockUnitaryHaar W n ∂matrixLaw W n := by
  let G (p : BandMatrix W n × Rotation W n) := F (unitaryBlockConjugation p.2 p.1)
  have hg : Measurable G := hF.comp measurable_unitaryBlockConjugation_joint
  exact (rotated_matrix_law.lintegral_comp hF).symm.trans (lintegral_prod G hg.aemeasurable)

theorem measurable_rowMark (i : Site W n) :
    Measurable (fun p : BandMatrix W n × ℂ ↦ rowMark i p.1 p.2) :=
  measurable_gaussianRowSpectralMark i (Function.Embedding.subtype (fun k ↦ support W n (i,k)))

private theorem measurable_at_rotation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → ℂ → ℝ≥0∞) (hg : Measurable (fun p : X × ℂ ↦ g p.1 p.2))
    {h : ℂ × X → ℝ≥0∞} (hh : Measurable h) {T : Y → X} (hT : Measurable T) (z : ℂ) :
    Measurable (fun U ↦ g (T U) z * h (z,T U)) :=
  (hg.comp (hT.prodMk measurable_const)).mul (hh.comp (measurable_const.prodMk hT))

theorem rotation_eq_sum (i : Site W n) (f : ℂ → ℝ≥0∞) (b : ℝ)
    (A : BandMatrix W n) (U : Rotation W n) :
    boxRowMarkedSpectralSum (support W n) i (shareTest i b f) (unitaryBlockConjugation U A) =
      ∑ j, rowMark i (unitaryBlockConjugation U A) (orderedEigenvalues A j) *
        shareTest i b f (orderedEigenvalues A j,unitaryBlockConjugation U A) := by
  rw [boxRowMarkedSpectralSum,
    orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U A)]
  rfl

private theorem split_rotation {X Y I : Type*} [Fintype I]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (T : Y → X → X) (hT : ∀ A, Measurable (fun U ↦ T U A)) (E : X → I → ℂ)
    (g : X → ℂ → ℝ≥0∞) (hg : Measurable (fun p : X × ℂ ↦ g p.1 p.2))
    {h : ℂ × X → ℝ≥0∞} (hh : Measurable h) (F : X → ℝ≥0∞)
    (hF : ∀ A U, F (T U A) = ∑ j, g (T U A) (E A j) * h (E A j,T U A)) :
    (∫⁻ A, ∫⁻ U, F (T U A) ∂ν ∂μ) =
      ∫⁻ A, ∑ j, ∫⁻ U, g (T U A) (E A j) * h (E A j,T U A) ∂ν ∂μ := by
  apply lintegral_congr
  intro A
  let G (j : I) (U : Y) := g (T U A) (E A j) * h (E A j,T U A)
  have hG (j) : Measurable (G j) := measurable_at_rotation g hg hh (hT A) (E A j)
  exact (lintegral_congr (hF A)).trans (lintegral_finsetSum Finset.univ (f:=G) fun j _ ↦ hG j)

private theorem measurable_partial_rotation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : Y → X → X) (hT : Measurable (fun p : X × Y ↦ T p.2 p.1)) (A : X) :
    Measurable (fun U ↦ T U A) :=
  hT.comp (show Measurable (fun U : Y ↦ (A,U)) from measurable_const.prodMk measurable_id)

set_option maxHeartbeats 350000 in
theorem row_sum_rotation (i : Site W n) (f : ℂ → ℝ≥0∞) (hf : Measurable f) (b : ℝ) :
    (∫⁻ A, boxRowMarkedSpectralSum (support W n) i (shareTest i b f) A ∂matrixLaw W n) =
    ∫⁻ A, ∑ j, ∫⁻ U, rowMark i (unitaryBlockConjugation U A) (orderedEigenvalues A j) *
      shareTest i b f (orderedEigenvalues A j,unitaryBlockConjugation U A)
      ∂blockUnitaryHaar W n ∂matrixLaw W n := by
  have ht := measurable_shareTest i b hf
  have hF := measurable_boxRowMarkedSpectralSum (support W n) i ht
  have hU := measurable_partial_rotation (unitaryBlockConjugation (W:=W) (L:=n))
    measurable_unitaryBlockConjugation_joint
  exact (lintegral_rotation hF).trans (split_rotation (matrixLaw W n) (blockUnitaryHaar W n)
    unitaryBlockConjugation hU orderedEigenvalues (rowMark i) (measurable_rowMark i)
    ht (boxRowMarkedSpectralSum (support W n) i (shareTest i b f)) (rotation_eq_sum i f b))

set_option maxHeartbeats 1000000 in
theorem share_density_test (hn : 4 ≤ n) (i : Site (m+2) n)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c*((m+2:ℕ):ℝ) ≤ (m:ℝ)-b*((m+2:ℕ):ℝ)) :
    (∫⁻ z, boxRowMarkedDensity (support (m+2) n) i (shareTest i b f) z) ≤
    ENNReal.ofReal (2/c^2) * ∫⁻ z, boxRowMarkedDensity (support (m+2) n) i (shareTest i 0 f) z := by
  have hW : 0 < m+2 := by omega
  rw [← lintegral_ringRowMarkedSpectralSum hW i (measurable_shareTest i b hf),
    ← lintegral_ringRowMarkedSpectralSum hW i (measurable_shareTest i 0 hf),
    row_sum_rotation i f hf b,row_sum_rotation i f hf 0,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h : ∀ᵐ A ∂matrixLaw (m+2) n, ∀ j,
      (orderedEigenvalues A j,A) ∈ boxSpectralRegularSet (m+2) n := by
    filter_upwards [ae_charpoly_separable hW,ae_charpoly_coprime_principalMinors hW hn]
      with A hS hC j
    exact mem_boxSpectralRegularSet_orderedEigenvalues A hS hC j
  have hU := Measure.ae_ae_of_ae_prod (rotated_matrix_law.quasiMeasurePreserving.ae h)
  apply lintegral_mono_ae
  filter_upwards [h,hU] with A hA hAE
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply row_rotation_average hn i A _ (hA j) _ f hb hc hGap
  filter_upwards [hAE] with U hB
  have h' := hB j
  rwa [orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U A)] at h'

end NHBandPoisson.DirectionRing
