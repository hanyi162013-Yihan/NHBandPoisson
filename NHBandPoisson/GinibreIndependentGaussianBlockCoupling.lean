module

public import NHBandPoisson.GaussianBlockPolarLaw
public import NHBandPoisson.GinibreBlockMassCoupling

/-! Independent gamma block masses with independent Haar directions
reconstruct independent complex Gaussian blocks. The distance to the
equal-mass vector is an explicit average of gamma deviations. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace NHBandPoisson

theorem map_kernelSphere_gamma_reconstruct (k : ℕ) :
    ((kernelSphereLaw (Fin (k+1))).prod (gammaMeasure (k+1) 1)).map
      (fun p : (Fin (k+1)→ℂ)×ℝ ↦ (Real.sqrt p.2:ℂ) • p.1)=
      Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2)) := by
  let V := Fin (k+1)→ℂ
  let μ := Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2))
  let F (p : V×ℝ) := (Real.sqrt p.2:ℂ) • p.1
  let G (x : V) := (normalizedGaussianDirection x,directionLengthSq x)
  have hF : Measurable F := (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp measurable_snd)).smul measurable_fst
  have hG : Measurable G := measurable_normalizedGaussianDirection.prodMk continuous_directionLengthSq.measurable
  change (((kernelSphereLaw (Fin (k+1))).prod (gammaMeasure (k+1) 1)).map F)=μ
  rw [← map_standardGaussianDirection_mass k,Measure.map_map hF hG]
  have h : F∘G=id := by
    funext x
    by_cases hx : x=0
    · subst x
      simp [F,G,normalizedGaussianDirection]
    · have hr : 0<Real.sqrt (directionLengthSq x) := Real.sqrt_pos.mpr
        (lt_of_le_of_ne (directionLengthSq_nonneg x) (Ne.symm (mt (directionLengthSq_eq_zero_iff x).mp hx)))
      change (Real.sqrt (directionLengthSq x):ℂ) •
        ((↑((Real.sqrt (directionLengthSq x))⁻¹):ℂ) • x)=x
      rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_smul]
  rw [h,Measure.map_id]

theorem map_ginibreIndependentGaussianBlockCoupling (L k : ℕ) :
    (Measure.pi (fun _ : Fin L ↦ (kernelSphereLaw (Fin (k+1))).prod (gammaMeasure (k+1) 1))).map
      (fun x i ↦ (Real.sqrt (x i).2:ℂ) • (x i).1)=
      Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2))) := by
  let V := Fin (k+1)→ℂ
  let μ := (kernelSphereLaw (Fin (k+1))).prod (gammaMeasure (k+1) 1)
  let F (p : V×ℝ) := (Real.sqrt p.2:ℂ) • p.1
  have hF : Measurable F := (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp measurable_snd)).smul measurable_fst
  have hMap : μ.map F=Measure.pi (fun _ : Fin (k+1) ↦ circularGaussian (1/2)) :=
    map_kernelSphere_gamma_reconstruct k
  have hSigma (_ : Fin L) : SigmaFinite (μ.map F) := by rw [hMap]; infer_instance
  change ((Measure.pi (fun _ : Fin L ↦ μ)).map (fun x i ↦ F (x i)))=_
  rw [Measure.pi_map_pi (f:=fun _ : Fin L ↦ F) (hμ:=hSigma) (fun _ ↦ hF.aemeasurable),hMap]

theorem norm_sq_ginibreGaussianBlockCoupling_sub_uniform
    {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (y : Fin L→ℝ) (u : Fin L→Fin W→ℂ)
    (hu : ∀ i,directionLengthSq (u i)=1) :
    let N := (W:ℝ)*L
    ‖ginibreVectorOfBlockMass (fun i ↦ y i/N) u-ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u‖^2=
      (L:ℝ)⁻¹*∑ i,(Real.sqrt (y i/W)-1)^2 := by
  intro N
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  rw [norm_sq_ginibreVectorOfBlockMass_sub _ _ _ hu,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hSplit : y i/N=(L:ℝ)⁻¹*(y i/W) := by unfold N; field_simp
  rw [hSplit,Real.sqrt_mul (inv_nonneg.mpr hL'.le),← mul_sub_one, mul_pow,Real.sq_sqrt (inv_nonneg.mpr hL'.le)]

theorem norm_sub_quadraticForm_le_of_contraction {W L : ℕ}
    {A : EuclideanSpace ℂ (Fin L×Fin W)→L[ℂ]EuclideanSpace ℂ (Fin L×Fin W)} (hA : ‖A‖≤1)
    (u v : EuclideanSpace ℂ (Fin L×Fin W)) :
    ‖⟪u,A u⟫_ℂ-⟪v,A v⟫_ℂ‖≤(‖u‖+‖v‖)*‖u-v‖ := by
  have h : ⟪u,A u⟫_ℂ-⟪v,A v⟫_ℂ=⟪u-v,A u⟫_ℂ+⟪v,A (u-v)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  have hc (x : EuclideanSpace ℂ (Fin L×Fin W)) : ‖A x‖≤‖x‖ :=
    (A.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans_eq (one_mul _))
  rw [h]
  calc
    _ ≤ ‖u-v‖*‖A u‖+‖v‖*‖A (u-v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖u-v‖*‖u‖+‖v‖*‖u-v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hc u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hc (u-v)) (norm_nonneg _))
    _ = _ := by ring

end NHBandPoisson
