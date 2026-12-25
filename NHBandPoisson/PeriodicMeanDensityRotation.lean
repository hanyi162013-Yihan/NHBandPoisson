module

public import NHBandPoisson.RingPinnedDensity
public import NHBandPoisson.SpectralRotation
public import NHBandPoisson.PoissonUnfoldedMeanDensityLimit
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Rotational invariance of the spectrum gives pointwise rotational
invariance of the finite smooth density and its bulk limit. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal Topology ComplexConjugate

namespace NHBandPoisson

theorem ae_comp_density_eq_of_isometric_symmetry
    (d : ℂ → ℝ≥0∞) (hd : Measurable d) (ν : Measure ℂ) (c : ℝ≥0∞)
    (hDensity : ∀ F : ℂ → ℝ≥0∞,Measurable F →
      (∫⁻ w,d w*F w)=c*(∫⁻ w,F w ∂ν))
    (T : ℂ ≃ₗᵢ[ℝ] ℂ) (hν : ν.map T=ν) :
    (d ∘ T)=ᵐ[(volume:Measure ℂ)] d := by
  let e := T.symm
  have hT : Measurable T := T.continuous.measurable
  have he : Measurable e := T.symm.continuous.measurable
  have hνinv : ν.map e=ν := by
    calc
      _=(ν.map T).map e := by rw [hν]
      _=_ := by rw [Measure.map_map he hT,show (e ∘ T) = (id : ℂ→ℂ) from funext T.symm_apply_apply,Measure.map_id]
  apply ae_eq_of_lintegral_mul_spectralTest_eq (hd.comp hT) hd
  intro F hF
  have hFe : Measurable (F ∘ e) := hF.comp he
  have hTest : (∫⁻ w,d w*F (e w))=∫⁻ w,d (T w)*F w := by
    have h := T.measurePreserving.lintegral_comp (hd.mul hFe)
    change (∫⁻ w,d (T w)*F (e (T w)))=∫⁻ w,d w*F (e w) at h
    have hI (w : ℂ) : e (T w)=w := T.symm_apply_apply w
    simpa only [hI] using h.symm
  calc
    (∫⁻ w,(d ∘ T) w*F w)=(∫⁻ w,d w*F (e w)) := hTest.symm
    _=c*(∫⁻ w,F (e w) ∂ν) := hDensity (F ∘ e) hFe
    _=c*(∫⁻ w,F w ∂ν) := by rw [← lintegral_map hF he,hνinv]
    _=(∫⁻ w,d w*F w) := (hDensity F hF).symm

theorem finiteRingDensity_toReal_rotateComplex {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (θ : ℝ) (w : ℂ) :
    (finiteRingDensity W L (rotateComplex θ w)).toReal=(finiteRingDensity W L w).toReal := by
  let T := rotation (Circle.exp θ)
  have he : (T : ℂ → ℂ)=rotateComplex θ := by
    funext z
    simp only [T,rotation_apply,Circle.coe_exp,rotateComplex,mul_comm]
  have hMap : (expectedSpectrum (matrixLaw W L)).map T=expectedSpectrum (matrixLaw W L) := by
    rw [he]
    exact expectedSpectrum_matrixLaw_map_rotateComplex W L θ
  have hd : Measurable (finiteRingDensity W L) := (measurable_gaussianSpectrumDensity _ _).const_mul _
  have h := ae_comp_density_eq_of_isometric_symmetry _ hd _ _
    (lintegral_finiteRingDensity_mul_test_eq hW hL) T hMap
  have hContinuous := continuous_finiteRingDensity_toReal hW hL
  have hReal : (fun z ↦ (finiteRingDensity W L (T z)).toReal)=ᵐ[(volume:Measure ℂ)]
      (fun z ↦ (finiteRingDensity W L z).toReal) := h.mono fun _ hq ↦ congrArg ENNReal.toReal hq
  have hEq := Measure.eq_of_ae_eq hReal (hContinuous.comp T.continuous) hContinuous
  have hw := congrFun hEq w
  rw [he] at hw
  exact hw

theorem bulkMeanDensityLimit_rotateComplex {W : ℕ} (hW : 1≤W) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (θ : ℝ) {w : ℂ} (hw : w∈bulk δ) :
    bulkMeanDensityLimit W (rotateComplex θ w)=bulkMeanDensityLimit W w := by
  have hNorm : ‖rotateComplex θ w‖=‖w‖ := by
    rw [rotateComplex,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hr : rotateComplex θ w∈bulk δ := by
    unfold bulk at hw ⊢
    change ‖rotateComplex θ w‖^2≤1-δ
    rwa [hNorm]
  have hL := isBulkMeanDensity_bulkMeanDensityLimit W hW δ hδ hδ'
  have h1 := hL.tendsto_at hr
  have h2 := hL.tendsto_at hw
  apply tendsto_nhds_unique h1
  apply h2.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL₀
  exact (finiteRingDensity_toReal_rotateComplex (Nat.succ_le_iff.mp hW) hL₀ θ w).symm

theorem rotateComplex_arg_sub_eq_of_norm_eq {z w : ℂ} (h : ‖z‖=‖w‖) :
    rotateComplex (Complex.arg w-Complex.arg z) z=w := by
  let d := ((Complex.arg w-Complex.arg z:ℝ):ℂ)*Complex.I
  have he : (Complex.arg z:ℂ)*Complex.I+d=(Complex.arg w:ℂ)*Complex.I := by
    unfold d
    push_cast
    ring
  change z*Complex.exp d=w
  calc
    _=(((‖z‖:ℝ):ℂ)*Complex.exp ((Complex.arg z:ℂ)*Complex.I))*Complex.exp d :=
      congrArg (fun x ↦ x*Complex.exp d) (Complex.norm_mul_exp_arg_mul_I z).symm
    _=_ := by rw [mul_assoc,← Complex.exp_add,he,h,Complex.norm_mul_exp_arg_mul_I]

theorem finiteRingDensity_toReal_eq_of_norm_eq {W L : ℕ} (hW : 0<W) (hL : 0<L)
    {z w : ℂ} (h : ‖z‖=‖w‖) :
    (finiteRingDensity W L z).toReal=(finiteRingDensity W L w).toReal := by
  rw [← rotateComplex_arg_sub_eq_of_norm_eq h]
  exact (finiteRingDensity_toReal_rotateComplex hW hL _ _).symm

theorem bulkMeanDensityLimit_eq_of_norm_eq {W : ℕ} (hW : 1≤W) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {z w : ℂ} (hz : z∈bulk δ) (h : ‖z‖=‖w‖) :
    bulkMeanDensityLimit W z=bulkMeanDensityLimit W w := by
  have he := bulkMeanDensityLimit_rotateComplex hW hδ hδ' (Complex.arg w-Complex.arg z) hz
  rw [rotateComplex_arg_sub_eq_of_norm_eq h] at he
  exact he.symm

theorem bulkMeanDensityLimit_conj {W : ℕ} (hW : 1≤W) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {z : ℂ} (hz : z∈bulk δ) :
    bulkMeanDensityLimit W (conj z)=bulkMeanDensityLimit W z :=
  (bulkMeanDensityLimit_eq_of_norm_eq hW hδ hδ' hz (norm_star z).symm).symm

end NHBandPoisson
