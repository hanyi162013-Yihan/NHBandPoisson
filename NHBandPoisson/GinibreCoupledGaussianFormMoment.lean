module

public import NHBandPoisson.GinibreGaussianCouplingLaw
public import NHBandPoisson.GinibreQuadraticFormCoupling

/-! The normalized Gaussian vector in the block coupling has the
correct centered quadratic-form moments in the physical coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem lintegral_ginibreNormalizedGaussianForm_moment_le
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hContract : ‖A‖≤1) (m : ℕ) :
    let N := (Fintype.card I:ℝ)
    let r := 2/Real.sqrt N
    (∫⁻ x : I→ℂ,ENNReal.ofReal
      (|ginibreHermitianForm A ((Real.sqrt N)⁻¹ • WithLp.toLp 2 x)-A.trace.re/N|^m)
      ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2)))≤
        ENNReal.ofReal (r^m)*((m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))) := by
  intro N r
  let μ := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let C := (m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))
  have hN : 0<N := by unfold N; exact_mod_cast Fintype.card_pos
  have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
  have hr : 0≤r := div_nonneg (by positivity) hs.le
  have hScale (x : I→ℂ) : ginibreCenteredHermitianQuadratic A x/N=
      r*(ginibreCenteredHermitianQuadratic A x/(2*Real.sqrt N)) := by
    unfold r
    field_simp [hN.ne',hs.ne']
    rw [Real.sq_sqrt hN.le]
  have he (x : I→ℂ) :
      ENNReal.ofReal (|ginibreHermitianForm A ((Real.sqrt N)⁻¹ • WithLp.toLp 2 x)-A.trace.re/N|^m)=
        ENNReal.ofReal (r^m)*ENNReal.ofReal (|ginibreCenteredHermitianQuadratic A x/(2*Real.sqrt N)|^m) := by
    rw [ginibreHermitianForm_normalizedGaussian_sub_trace A x,hScale,abs_mul,abs_of_nonneg hr,
      mul_pow,ENNReal.ofReal_mul (pow_nonneg hr m)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (lintegral_ginibreCenteredHermitianQuadratic_contraction_moment_le A hA hContract m)

theorem ginibreVectorOfBlockMass_gamma_eq_normalized {W L : ℕ} (N : ℝ)
    (u : Fin L→Fin W→ℂ) (y : Fin L→ℝ) (hy : ∀ i,0≤y i) :
    ginibreVectorOfBlockMass (fun i ↦ y i/N) u=
      (Real.sqrt N)⁻¹ • WithLp.toLp 2 (ginibreCoupledGaussianRaw (u,y)) := by
  ext ⟨i,j⟩
  change (Real.sqrt (y i/N):ℂ)*u i j=(Real.sqrt N)⁻¹ • ((Real.sqrt (y i):ℂ)*u i j)
  rw [Real.sqrt_div (hy i),div_eq_inv_mul,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

omit [Nonempty I] in
theorem measurable_ginibreNormalizedGaussianForm_power (A : Matrix I I ℂ) (N : ℝ) (m : ℕ) :
    Measurable (fun x : I→ℂ ↦ ENNReal.ofReal
      (|ginibreHermitianForm A ((Real.sqrt N)⁻¹ • WithLp.toLp 2 x)-A.trace.re/N|^m)) := by
  let S (x : I→ℂ) : EuclideanSpace ℂ I := (Real.sqrt N)⁻¹ • WithLp.toLp 2 x
  have hS : Measurable S := (measurable_const (a:=(Real.sqrt N)⁻¹)).smul (WithLp.measurable_toLp 2 (I→ℂ))
  have hA : Measurable (ginibreHermitianForm A) := (continuous_ginibreHermitianForm A).measurable
  let F (x : I→ℂ) := ginibreHermitianForm A (S x)-A.trace.re/N
  have hF : Measurable F := (hA.comp hS).sub_const _
  exact ((continuous_abs.measurable.comp hF).pow_const m).ennreal_ofReal

set_option maxHeartbeats 6500000 in
theorem lintegral_ginibreCoupledGaussianForm_moment_le (L k : ℕ) (hL : 0<L)
    (A : Matrix (Fin L×Fin (k+1)) (Fin L×Fin (k+1)) ℂ) (hA : A.IsHermitian) (hContract : ‖A‖≤1)
    (m : ℕ) :
    let W := k+1
    let N := (W:ℝ)*L
    let r := 2/Real.sqrt N
    (∫⁻ p : (Fin L→Fin W→ℂ)×(Fin L→ℝ),
      ENNReal.ofReal (|ginibreHermitianForm A (ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1)-A.trace.re/N|^m)
      ∂((Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))).prod
        (Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1))))≤
          ENNReal.ofReal (r^m)*((m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2)))) := by
  intro W N r
  let μ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
  let ν := Measure.pi (fun _ : Fin L ↦ gammaMeasure W 1)
  have hW : 0<W := Nat.succ_pos _
  have : Nonempty (Fin L×Fin W) := ⟨⟨⟨0,hL⟩,⟨0,hW⟩⟩⟩
  let _ : IsProbabilityMeasure (gammaMeasure W 1) :=
    isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hW) zero_lt_one
  let G (x : Fin L×Fin W→ℂ) := ENNReal.ofReal
    (|ginibreHermitianForm A ((Real.sqrt N)⁻¹ • WithLp.toLp 2 x)-A.trace.re/N|^m)
  have hG : Measurable G := measurable_ginibreNormalizedGaussianForm_power A N m
  have hOne (i : Fin L) : ∀ᵐ y ∂ν,0≤y i :=
    (measurePreserving_eval (μ:=fun _ : Fin L ↦ gammaMeasure W 1) i).quasiMeasurePreserving.ae
      (ae_realShapeGamma_nonneg W 1)
  have hAll : ∀ᵐ y ∂ν,∀ i,0≤y i := ae_all_iff.mpr hOne
  have hP : ∀ᵐ p : (Fin L→Fin W→ℂ)×(Fin L→ℝ) ∂μ.prod ν,∀ i,0≤p.2 i :=
    (measurePreserving_snd : MeasurePreserving (Prod.snd : (Fin L→Fin W→ℂ)×(Fin L→ℝ)→_) (μ.prod ν) ν)
      |>.quasiMeasurePreserving.ae hAll
  let F (p : (Fin L→Fin W→ℂ)×(Fin L→ℝ)) :=
    ENNReal.ofReal (|ginibreHermitianForm A (ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1)-A.trace.re/N|^m)
  have he : F =ᵐ[μ.prod ν] (G∘ginibreCoupledGaussianRaw) := by
    filter_upwards [hP] with p hp
    unfold F
    rw [ginibreVectorOfBlockMass_gamma_eq_normalized N p.1 p.2 hp]
    rfl
  change (∫⁻ p,F p ∂μ.prod ν)≤_
  have hMap : (μ.prod ν).map ginibreCoupledGaussianRaw=
      Measure.pi (fun _ : Fin L×Fin W ↦ circularGaussian (1/2)) := by
    simpa only [μ,ν,W,Nat.cast_succ] using map_ginibreCoupledGaussianRaw L k
  have hCard : (Fintype.card (Fin L×Fin W):ℝ)=N := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,N,mul_comm]
  have h := lintegral_ginibreNormalizedGaussianForm_moment_le A hA hContract m
  dsimp only at h
  rw [hCard] at h
  calc
    _ = ∫⁻ p,(G∘ginibreCoupledGaussianRaw) p ∂μ.prod ν := lintegral_congr_ae he
    _ = ∫⁻ x,G x ∂(μ.prod ν).map ginibreCoupledGaussianRaw :=
      (lintegral_map hG measurable_ginibreCoupledGaussianRaw).symm
    _ = ∫⁻ x,G x ∂Measure.pi (fun _ : Fin L×Fin W ↦ circularGaussian (1/2)) :=
      congrArg (fun μ' : Measure (Fin L×Fin W→ℂ) ↦ ∫⁻ x,G x ∂μ') hMap
    _ ≤ _ := h

end NHBandPoisson
