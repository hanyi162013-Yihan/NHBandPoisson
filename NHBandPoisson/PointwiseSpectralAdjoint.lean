module

public import NHBandPoisson.PointwiseRightEigenlineMarginal
public import NHBandPoisson.OpenLeftPointwiseEigenlineKernel
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Conjugate transposition exchanges the spectral slices at conjugate
parameters. The pointwise versions inherit this symmetry everywhere. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem sum_orderedEigenvalues_adjoint {R : Type*} [AddCommMonoid R]
    (A : BandMatrix W ℓ) (F : ℂ→R) :
    (∑ j,F (orderedEigenvalues Aᴴ j))=∑ j,F (conj (orderedEigenvalues A j)) := by
  have hPoly : (Aᴴ).charpoly=A.charpoly.map (starRingEnd ℂ) := by
    rw [show Aᴴ=Aᵀ.map (starRingEnd ℂ) from rfl,Matrix.charpoly_map,Matrix.charpoly_transpose]
  have hRoots : (Aᴴ).charpoly.roots=A.charpoly.roots.map (starRingEnd ℂ) := by
    rw [hPoly]
    exact (Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots.symm).symm
  rw [sum_orderedEigenvalues_eq_sum_roots Aᴴ F,
    sum_orderedEigenvalues_eq_sum_roots A (fun z ↦ F (conj z)),hRoots,Multiset.map_map]
  rfl

noncomputable def adjointSpectralMatrixKernel (K : Kernel ℂ (BandMatrix W ℓ)) :
    Kernel ℂ (BandMatrix W ℓ) :=
  (K.comap Complex.conjCLE Complex.conjCLE.continuous.measurable).map Matrix.conjTranspose

instance (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] :
    IsMarkovKernel (adjointSpectralMatrixKernel K) :=
  Kernel.IsMarkovKernel.map _ (continuous_adjoint W ℓ).measurable

theorem lintegral_adjointSpectralMatrixKernel (K : Kernel ℂ (BandMatrix W ℓ))
    (z : ℂ) {F : BandMatrix W ℓ→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ A,F A ∂adjointSpectralMatrixKernel K z)=∫⁻ A,F Aᴴ ∂K (conj z) := by
  unfold adjointSpectralMatrixKernel
  rw [Kernel.lintegral_map _ (continuous_adjoint W ℓ).measurable _ hF,Kernel.comap_apply]
  rfl

set_option maxHeartbeats 1100000 in
private theorem lintegral_adjointSpectralMatrixKernel_weighted (hμ : Measure (BandMatrix W ℓ))
    (hAdj : hμ.map Matrix.conjTranspose=hμ)
    (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] {d : ℂ→ℝ≥0∞} (hd : Measurable d)
    (hDis : ∀ {H : ℂ × BandMatrix W ℓ→ℝ≥0∞},Measurable H →
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂hμ)=
        ∫⁻ z,d z*∫⁻ A,H (z,A) ∂K z)
    {H : ℂ × BandMatrix W ℓ→ℝ≥0∞} (hH : Measurable H) :
    (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂hμ)=
      ∫⁻ z,d (conj z)*∫⁻ A,H (z,A) ∂adjointSpectralMatrixKernel K z := by
  let Q := adjointSpectralMatrixKernel K
  let H' (p : ℂ × BandMatrix W ℓ) := H (conj p.1,p.2ᴴ)
  let G (A : BandMatrix W ℓ) := ∑ j,H (orderedEigenvalues A j,A)
  have hH' : Measurable H' := hH.comp
    ((Complex.conjCLE.continuous.measurable.comp measurable_fst).prodMk
      ((continuous_adjoint W ℓ).measurable.comp measurable_snd))
  have hG : Measurable G := Finset.measurable_fun_sum _ (fun j _ ↦ hH.comp
    ((measurable_orderedEigenvalues.eval (a:=j)).prodMk measurable_id))
  have hConj : MeasurePreserving Complex.conjLIE := Complex.conjLIE.measurePreserving
  let B (z : ℂ) := d (conj z)*(∫⁻ A,H (z,A) ∂Q z)
  have hB : Measurable B := (hd.comp Complex.conjCLE.continuous.measurable).mul hH.lintegral_kernel_prod_right'
  have hTest (z : ℂ) : B (conj z)=d z*(∫⁻ A,H' (z,A) ∂K z) := by
    have hHz : Measurable (fun A : BandMatrix W ℓ ↦ H (conj z,A)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    unfold B
    rw [lintegral_adjointSpectralMatrixKernel K _ hHz]
    simp only [starRingEnd_apply,star_star]
    rfl
  have he (A : BandMatrix W ℓ) : G Aᴴ=∑ j,H' (orderedEigenvalues A j,A) :=
    sum_orderedEigenvalues_adjoint A (fun w ↦ H (w,Aᴴ))
  have hA : (∫⁻ A,G A ∂hμ)=∫⁻ A,∑ j,H' (orderedEigenvalues A j,A) ∂hμ := by
    calc
      _ = ∫⁻ A,G A ∂hμ.map Matrix.conjTranspose := by rw [hAdj]
      _ = ∫⁻ A,G Aᴴ ∂hμ := lintegral_map hG (continuous_adjoint W ℓ).measurable
      _ = _ := lintegral_congr he
  change (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,G A ∂hμ)=∫⁻ z,B z
  rw [hA,hDis hH']
  calc
    _ = ∫⁻ z,B (Complex.conjLIE z) := lintegral_congr (fun z ↦ (hTest z).symm)
    _ = _ := hConj.lintegral_comp hB

set_option maxHeartbeats 1300000 in
private theorem adjointSpectralMatrixKernel_eq_of_lintegral (hW : 0<W) (hℓ : 0<ℓ)
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hAdj : μ.map Matrix.conjTranspose=μ)
    (K : Kernel ℂ (BandMatrix W ℓ)) [IsMarkovKernel K] {d : ℂ→ℝ≥0∞} (hPos : ∀ z,d z≠0)
    (hTop : ∀ z,d z≠⊤)
    (hCt : ∀ {F : BandMatrix W ℓ→ℝ≥0∞},Measurable F → (∀ A,F A≤1) →
      Continuous (fun z ↦ d z*(∫⁻ A,F (A-z • 1) ∂K z)))
    (hDis : ∀ {H : ℂ × BandMatrix W ℓ→ℝ≥0∞},Measurable H →
      (((W*ℓ:ℕ):ℝ≥0∞)⁻¹)*(∫⁻ A,∑ j,H (orderedEigenvalues A j,A) ∂μ)=
        ∫⁻ z,d z*∫⁻ A,H (z,A) ∂K z) :
    adjointSpectralMatrixKernel K=K := by
  let Q := adjointSpectralMatrixKernel K
  have hd : Continuous d := by
    simpa only [lintegral_const,measure_univ,mul_one] using
      hCt (measurable_const (a:=(1:ℝ≥0∞))) (fun _ ↦ le_rfl)
  have hDisQ := @lintegral_adjointSpectralMatrixKernel_weighted W ℓ μ hAdj K _ d hd.measurable hDis
  have hDC : (fun z ↦ d (conj z))=d := by
    refine Measure.eq_of_ae_eq
      (ae_eq_of_lintegral_mul_spectralTest_eq (hd.measurable.comp Complex.conjCLE.continuous.measurable)
        hd.measurable ?_) (hd.comp Complex.conjCLE.continuous) hd
    intro f hf
    let H (p : ℂ × BandMatrix W ℓ) := f p.1
    have hH : Measurable H := hf.comp measurable_fst
    have he := (hDisQ hH).symm.trans (hDis hH)
    simpa only [H,lintegral_const,measure_univ,mul_one] using he
  have hFin : (∫⁻ z,d z)≠⊤ := by
    have h := hDis (measurable_const (a:=(1:ℝ≥0∞)))
    simp only [lintegral_const,measure_univ,mul_one,Finset.sum_const] at h
    rw [← h,nsmul_eq_mul,mul_one]
    have hN : ((W*ℓ:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast (Nat.mul_pos hW hℓ).ne'
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN) (ENNReal.natCast_ne_top _)
  have hAE : Q=ᵐ[(volume : Measure ℂ)] K := by
    apply ae_spectralMatrixKernel_eq_of_lintegral hd.measurable hPos hFin
    intro H hH
    have he := (hDisQ hH).symm.trans (hDis hH)
    change (fun z ↦ d (conj z)) = d at hDC
    simpa only [congrFun hDC] using he
  refine spectralMatrixKernel_eq_of_continuousShiftTest hPos hTop ?_ hCt hAE
  intro F hF hB
  let G (A : BandMatrix W ℓ) := F Aᴴ
  have hG : Measurable G := hF.comp (continuous_adjoint W ℓ).measurable
  have hCtG := (hCt hG (fun A ↦ hB Aᴴ)).comp Complex.conjCLE.continuous
  have hEq (z : ℂ) : d z*(∫⁻ A,F (A-z • 1) ∂Q z)=
      d (conj z)*(∫⁻ A,G (A-(conj z) • 1) ∂K (conj z)) := by
    have hFz : Measurable (fun A : BandMatrix W ℓ ↦ F (A-z • 1)) :=
      hF.comp (continuous_id.sub continuous_const).measurable
    rw [lintegral_adjointSpectralMatrixKernel K z hFz,congrFun hDC z]
    congr 1
    apply lintegral_congr
    intro A
    dsimp only [G]
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    simp only [starRingEnd_apply,star_star]
  change Continuous (fun z ↦ d z*(∫⁻ A,F (A-z • 1) ∂Q z))
  simp_rw [hEq]
  exact hCtG

theorem ringPointwiseSpectralMatrixKernel_adjoint (hW : 0<W) (hℓ : 4≤ℓ) (i : Site W ℓ) :
    adjointSpectralMatrixKernel (ringPointwiseSpectralMatrixKernel i)=ringPointwiseSpectralMatrixKernel i := by
  let : IsMarkovKernel (ringPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_ringPointwiseSpectralMatrixKernel hW hℓ i
  refine adjointSpectralMatrixKernel_eq_of_lintegral hW (by omega)
    (matrixLaw W ℓ) (matrixLaw_map_adjoint W ℓ) (ringPointwiseSpectralMatrixKernel i)
    (fun z ↦ ?_) (finiteRingDensity_ne_top hW (by omega))
    (continuous_ringPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ i)
    (lintegral_ringPointwiseSpectralMatrixKernel hW hℓ i)
  rw [← pinnedDiagonalSlicePartition_eq_ringDensity hW hℓ i]
  exact (ringPinnedDiagonalSlicePartition_pos hW hℓ i z).ne'

theorem openPointwiseSpectralMatrixKernel_adjoint (hW : 0<W) (hℓ : 0<ℓ) (i : Site W ℓ) :
    adjointSpectralMatrixKernel (openPointwiseSpectralMatrixKernel i)=openPointwiseSpectralMatrixKernel i := by
  let : IsMarkovKernel (openPointwiseSpectralMatrixKernel i) :=
    isMarkovKernel_openPointwiseSpectralMatrixKernel hW hℓ i
  exact adjointSpectralMatrixKernel_eq_of_lintegral hW hℓ
    (openMatrixLaw W ℓ) (openMatrixLaw_map_adjoint W ℓ) (openPointwiseSpectralMatrixKernel i)
    (fun z ↦ (finiteOpenDensity_pos hW hℓ z).ne') (finiteOpenDensity_ne_top hW hℓ)
    (continuous_openPointwiseSpectralMatrixKernel_weightedShiftTest hW hℓ i)
    (lintegral_openPointwiseSpectralMatrixKernel hW hℓ i)

end NHBandPoisson
