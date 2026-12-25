module

public import NHBandPoisson.JointPhaseFibreMeasurability
public import NHBandPoisson.OpenRegularProfileParameters
public import NHBandPoisson.DensityNormalization

/-! The overlap at fixed masses on the path, with the same-block mass
normalization in Lemma 8.2. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators NNReal ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

/-- The coefficient of each within-block angle in the normalized overlap. -/
noncomputable def pathSameBlockOverlapAmplitude (u t : Fin (n+1) → ℝ) : Fin (n+1) → ℂ :=
  fun j ↦ (Real.sqrt (u j*t j/(∑ k,u k*t k)):ℂ)

theorem sum_norm_sq_pathSameBlockOverlapAmplitude (u t : Fin (n+1) → ℝ)
    (hu : ∀ j,0<u j) (ht : ∀ j,0<t j) :
    (∑ j,‖pathSameBlockOverlapAmplitude u t j‖^2)=1 := by
  have h : 0<∑ k,u k*t k := Finset.sum_pos (fun j _ ↦ mul_pos (hu j) (ht j)) Finset.univ_nonempty
  have hSq (j : Fin (n+1)) : ‖pathSameBlockOverlapAmplitude u t j‖^2=u j*t j/(∑ k,u k*t k) := by
    unfold pathSameBlockOverlapAmplitude
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
    exact div_nonneg (mul_nonneg (hu j).le (ht j).le) h.le
  simp_rw [hSq]
  rw [← Finset.sum_div,div_self h.ne']

/-- The paper's overlap, computed from the two masses and relative angles. -/
noncomputable def pathSameBlockOverlap (W : ℕ) (u t : Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℂ) : ℝ :=
  (W+2:ℝ)*‖∑ j,pathSameBlockOverlapAmplitude u t j*w j‖^2

theorem pathSameBlockOverlap_eq_line (W : ℕ) (l r : BandVector (W+2) (n+1))
    (hu : ∀ j,0<blockMass l j) (ht : ∀ j,0<blockMass r j) :
    pathSameBlockOverlap W (blockMass l) (blockMass r) (pathPhaseBlockAngles l r)=
      (W+2:ℝ)*‖∑ i,conj (l i)*r i‖^2/(∑ k,blockMass l k*blockMass r k) := by
  let u := blockMass l
  let t := blockMass r
  let M := ∑ k,u k*t k
  have hM : 0<M := Finset.sum_pos (fun j _ ↦ mul_pos (hu j) (ht j)) Finset.univ_nonempty
  have h (j : Fin (n+1)) : pathSameBlockOverlapAmplitude u t j=
      (Real.sqrt M:ℂ)⁻¹*(Real.sqrt (u j*t j):ℂ) := by
    unfold pathSameBlockOverlapAmplitude
    rw [Real.sqrt_div (mul_nonneg (hu j).le (ht j).le),Complex.ofReal_div,div_eq_mul_inv,mul_comm]
  rw [pathPhaseOverlap_eq_blockAngles l r hu ht]
  change (W+2:ℝ)*‖∑ j,pathSameBlockOverlapAmplitude u t j*pathPhaseBlockAngles l r j‖^2=
    (W+2:ℝ)*‖∑ j,(Real.sqrt (u j*t j):ℂ)*pathPhaseBlockAngles l r j‖^2/M
  simp_rw [h,mul_assoc,← Finset.mul_sum,norm_mul,mul_pow]
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt hM.le]
  ring

theorem measurable_pathSameBlockOverlap (W : ℕ) (u t : Fin (n+1) → ℝ) :
    Measurable (pathSameBlockOverlap W u t) := by
  unfold pathSameBlockOverlap
  exact ((Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).const_mul _).norm.pow_const 2).const_mul _

theorem exists_lintegral_pathSameBlockOverlap_sq_le {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧ ∀ (n W : ℕ), 4/c≤(W+2:ℝ) →
      ∀ (u t : Fin (n+1) → ℝ), (∀ j,0<u j) →
      ∀ z : ℂ, ‖z‖≤1 → pathPhaseProfileRegular c z t →
      (∫⁻ w,pathPhaseAngleFibre W u t z w*ENNReal.ofReal ((pathSameBlockOverlap W u t w)^2)
          ∂pathPhaseAnglePi W n)≤
        K*∫⁻ w,pathPhaseAngleFibre W u t z w ∂pathPhaseAnglePi W n := by
  obtain ⟨K,hK,hBound⟩ := exists_lintegral_alignedGibbs_overlap_le hc hc' (by norm_num : 0≤(20:ℝ))
  refine ⟨K,hK,?_⟩
  intro n W hW u t hu z hz hReg
  let a := pathSameBlockOverlapAmplitude u t
  let H (w : Fin (n+1) → ℂ) := ENNReal.ofReal ((pathSameBlockOverlap W u t w)^2)
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp ((measurable_pathSameBlockOverlap W u t).pow_const 2)
  rw [lintegral_pathPhaseAngleFibre_gibbs W u t hu z H hH]
  have hOne := lintegral_pathPhaseAngleFibre_gibbs W u t hu z 1 measurable_const
  simp only [Pi.one_apply,mul_one] at hOne
  rw [hOne]
  have h := hBound n W hW u t hu hReg.1 z hz (pathPhaseProfileRegular_neighborRatios hReg)
    (pathPhaseProfileRegular_margins hReg) (pathPhaseEntryVariance W) a
    (sum_norm_sq_pathSameBlockOverlapAmplitude u t hu hReg.1)
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left h zero_le

abbrev PathMassPair (n : ℕ) := (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ)

private theorem measurable_pathPhaseAngleFibre_massAngle (W : ℕ) (z : ℂ) :
    Measurable (fun p : PathMassPair n × (Fin (n+1) → ℂ) ↦ pathPhaseAngleFibre W p.1.1 p.1.2 z p.2) :=
  measurable_pathPhaseAngleFibre_comp W measurable_fst.fst measurable_fst.snd measurable_const measurable_snd

/-- Relative-angle law at fixed spectral parameter and two prescribed mass profiles. -/
noncomputable def pathFixedMassAngleLaw (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ) :
    Measure (Fin (n+1) → ℂ) :=
  normalizedDensityMeasure (pathPhaseAnglePi W n) (fun p : PathMassPair n × (Fin (n+1) → ℂ) ↦
    pathPhaseAngleFibre W p.1.1 p.1.2 z p.2) 0 (u,t)

theorem isProbabilityMeasure_pathFixedMassAngleLaw (W : ℕ) (u t : Fin (n+1) → ℝ) (z : ℂ)
    (h : (∫⁻ w,pathPhaseAngleFibre W u t z w ∂pathPhaseAnglePi W n)≠⊤) :
    IsProbabilityMeasure (pathFixedMassAngleLaw W u t z) :=
  isProbabilityMeasure_normalizedDensityMeasure _ h

theorem measurable_lintegral_pathFixedMassAngleLaw (W : ℕ) (z : ℂ)
    {F : PathMassPair n × (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun m ↦ ∫⁻ w,F (m,w) ∂pathFixedMassAngleLaw W m.1 m.2 z) := by
  let D (p : PathMassPair n × (Fin (n+1) → ℂ)) := pathPhaseAngleFibre W p.1.1 p.1.2 z p.2
  let Z := densityPartition (pathPhaseAnglePi W n) D
  have hD : Measurable D := measurable_pathPhaseAngleFibre_massAngle W z
  have hZ : Measurable Z := hD.lintegral_prod_right'
  have hA : Measurable (fun m ↦ (Z m)⁻¹*∫⁻ w,D (m,w)*F (m,w) ∂pathPhaseAnglePi W n) :=
    hZ.inv.mul (hD.mul hF).lintegral_prod_right'
  have hB : Measurable (fun m ↦ F (m,0)) := hF.comp (measurable_id.prodMk measurable_const)
  have hSet : MeasurableSet {m | Z m=0} := measurableSet_eq_fun hZ measurable_const
  have he (m : PathMassPair n) :
      (∫⁻ w,F (m,w) ∂pathFixedMassAngleLaw W m.1 m.2 z)=
        if m∈{p | Z p=0} then F (m,0) else (Z m)⁻¹*∫⁻ w,D (m,w)*F (m,w) ∂pathPhaseAnglePi W n := by
    change (∫⁻ w,F (m,w) ∂normalizedDensityMeasure (pathPhaseAnglePi W n) D 0 m)=_
    have h : Measurable (fun w : Fin (n+1) → ℂ ↦ F (m,w)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    by_cases hz : Z m=0
    · rw [normalizedDensityMeasure,ite_eq_left hz,ite_eq_left (show m∈{p | Z p=0} from hz),lintegral_dirac]
    · rw [ite_eq_right (show m∉{p | Z p=0} from hz),lintegral_normalizedDensityMeasure _ hD hz h]
  simp_rw [he]
  exact Measurable.ite hSet hB hA

theorem lintegral_pathPhaseAngleFibre_eq_angularLaw (W : ℕ) (z : ℂ) (m : PathMassPair n)
    (hf : (∫⁻ w,pathPhaseAngleFibre W m.1 m.2 z w ∂pathPhaseAnglePi W n)≠⊤)
    {F : (Fin (n+1) → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w,pathPhaseAngleFibre W m.1 m.2 z w*F w ∂pathPhaseAnglePi W n)=
      (∫⁻ w,pathPhaseAngleFibre W m.1 m.2 z w ∂pathPhaseAnglePi W n)*
        ∫⁻ w,F w ∂pathFixedMassAngleLaw W m.1 m.2 z :=
  lintegral_density_eq_partition_mul _ (measurable_pathPhaseAngleFibre_massAngle W z) hf hF

/-- The bounded second moment on every regular profile with finite angle normalization. -/
theorem lemma8_2_fixedMassAngleLaw {c : ℝ} (hc : 0<c) (hc' : c≤1) :
    ∃ K : ℝ≥0∞, K≠⊤ ∧ ∀ (n W : ℕ), 4/c≤(W+2:ℝ) →
      ∀ (u t : Fin (n+1) → ℝ), (∀ j,0<u j) →
      ∀ z : ℂ, ‖z‖≤1 → pathPhaseProfileRegular c z t →
      (∫⁻ w,pathPhaseAngleFibre W u t z w ∂pathPhaseAnglePi W n)≠⊤ →
      (∫⁻ w,ENNReal.ofReal ((pathSameBlockOverlap W u t w)^2)
          ∂pathFixedMassAngleLaw W u t z)≤K := by
  obtain ⟨K,hK,hBound⟩ := exists_lintegral_pathSameBlockOverlap_sq_le hc hc'
  refine ⟨K,hK,?_⟩
  intro n W hW u t hu z hz hReg hf
  let D (p : PathMassPair n × (Fin (n+1) → ℂ)) := pathPhaseAngleFibre W p.1.1 p.1.2 z p.2
  let Z := densityPartition (pathPhaseAnglePi W n) D (u,t)
  let H (w : Fin (n+1) → ℂ) := ENNReal.ofReal ((pathSameBlockOverlap W u t w)^2)
  have hD : Measurable D := measurable_pathPhaseAngleFibre_massAngle W z
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp ((measurable_pathSameBlockOverlap W u t).pow_const 2)
  change (∫⁻ w,H w ∂normalizedDensityMeasure (pathPhaseAnglePi W n) D 0 (u,t))≤K
  by_cases hZ : Z=0
  · rw [normalizedDensityMeasure,ite_eq_left hZ,lintegral_dirac 0 H]
    simp [H,pathSameBlockOverlap]
  · rw [lintegral_normalizedDensityMeasure _ hD hZ hH]
    calc
      _ ≤ Z⁻¹*(K*Z) := mul_le_mul_of_nonneg_left (hBound n W hW u t hu z hz hReg) zero_le
      _ = K := by rw [mul_left_comm,ENNReal.inv_mul_cancel hZ hf,mul_one]

end NHBandPoisson
