module

public import NHBandPoisson.JointPhaseFibreProjection
public import NHBandPoisson.JointPhaseDetWeight

/-! The aligned Gaussian integral at fixed angles leaves a Lebesgue
integral over the bond amplitudes and the transverse determinant moment. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem continuous_pathPhaseLiftMatrix :
    Continuous (pathPhaseLiftMatrix (n:=n) W) := by
  apply continuous_matrix
  intro p q
  unfold pathPhaseLiftMatrix
  simp only [Matrix.of_apply]
  split
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

theorem measurePreserving_pathPhaseSupportedSample (σ : ℝ≥0) :
    MeasurePreserving (fun x : PathPhaseNoiseSample W n ↦ fun p : PathPhaseSupportedEntry W n ↦ x p.val)
      (pathPhaseNoiseLaw W n σ) (Measure.pi (fun _ : PathPhaseSupportedEntry W n ↦ circularGaussian σ)) := by
  let I := PathPhaseSite W n × PathPhaseSite W n
  let q : I → Prop := fun p ↦ OpenAdjacent p.1.1 p.2.1
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ circularGaussian σ) q
  exact measurePreserving_fst.comp h

noncomputable def pathPhaseMixedEnergy (u t : Fin (n+1) → ℝ) (z : ℂ) (w : Fin (n+1) → ℂ) : ℝ :=
  ‖z‖^2*(∑ j,(1-‖w j‖^2)*(u j/pathProfileWindow u j+t j/pathProfileWindow t j))

set_option maxHeartbeats 3000000 in
theorem lintegral_pathPhaseAlignedFibre {J : Type*} [Fintype J] [DecidableEq J]
    {σ : ℝ≥0} (hσ : 0<σ) (u t : Fin (n+1) → ℝ) (hu : ∀ j,0<u j) (ht : ∀ j,0<t j)
    (B : Matrix (PathPhaseSupportedEntry W n) J ℂ) (hB : (Bᴴ*B).det≠0)
    (hRange : ∀ v : PathPhaseSupportedEntry W n → ℂ,
      (∃ y, B*ᵥy=v) ↔ pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ᵥ*assembleOpen v=0 ∧
        assembleOpen v*ᵥpathPhaseLiftVector W (pathPhaseAlignedAmplitude t)=0)
    (w : Fin (n+1) → ℂ) (hw : ∀ j,‖w j‖≤1) (z : ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    let s := pathPhaseSupportedValues (z • pathPhaseAngleShift W w)
    let P := kernelCoordinateProjection B
    let T := pathPhaseAmplitudeBasis u t
    let E := pathPhaseMixedEnergy u t z w
    ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^n)*
      (ENNReal.ofReal (Real.exp (-directionLengthSq (s-P*ᵥs)/(2*(σ:ℝ))))*
        ∫⁻ x, ENNReal.ofReal (‖(assembleOpen (P*ᵥ(x-s))+pathPhaseLiftMatrix W A).det‖^4)
          ∂Measure.pi (fun _ : PathPhaseSupportedEntry W n ↦ circularGaussian σ))=
      ENNReal.ofReal (Tᴴ*T).det.re*
        ∫⁻ y, ENNReal.ofReal (Real.exp (-(‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2+E)/(2*(σ:ℝ))))*
            ENNReal.ofReal (pathPhaseDetWeight W σ u t z (A+pathAmplitudeExpansion u t y) w) := by
  intro s P T E
  let X := PathPhaseNoiseSample W n
  let I := PathPhaseSupportedEntry W n
  let K := PathPhaseAmplitudeEntry n
  let μ := Measure.pi (fun _ : I ↦ circularGaussian σ)
  let ν := Measure.pi (fun _ : K ↦ circularGaussian σ)
  let ξ := pathPhaseNoiseLaw W n σ
  let S := pathPhaseAngleShift W w
  let M := pathPhaseTransverseMean W u t w
  let a := pathPhaseAmplitudeValues (z • Matrix.diagonal w)
  let Q := kernelCoordinateProjection T
  let F₀ (y : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (h : PathPhaseMatrix W n) :=
    ENNReal.ofReal (‖(pathPhaseLiftMatrix W (A+y)+(-z) • M+h).det‖^4)
  let H (y : K → ℂ) := ∫⁻ x, F₀ (pathPhaseAssembleAmplitude y)
    (pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)) ∂ξ
  have hF₀ : Measurable (fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × PathPhaseMatrix W n ↦ F₀ p.1 p.2) := by
    unfold F₀
    let f (p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × PathPhaseMatrix W n) :=
      pathPhaseLiftMatrix W (A+p.1)+(-z) • M+p.2
    have hf : Measurable f := by
      apply Measurable.of_eval_matrix
      intro i j
      have hA : Measurable (fun D : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ pathPhaseLiftMatrix W (A+D) i j) :=
        (((continuous_pathPhaseLiftMatrix.comp (continuous_const.add continuous_id)).matrix_elem i j)).measurable
      change Measurable (fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × PathPhaseMatrix W n ↦
        pathPhaseLiftMatrix W (A+p.1) i j+((-z) • M) i j+p.2 i j)
      exact ((hA.comp measurable_fst).add_const _).add (measurable_snd.eval_matrix)
    let g (Z : PathPhaseMatrix W n) := ENNReal.ofReal (‖Z.det‖^4)
    have hg : Measurable g := by
      change Measurable (ENNReal.ofReal ∘ (fun Z : PathPhaseMatrix W n ↦ ‖Z.det‖^4))
      exact ENNReal.measurable_ofReal.comp (continuous_id.matrix_det.norm.pow 4).measurable
    exact hg.comp hf
  have hN : Measurable (fun x : X ↦ pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)) :=
    ((continuous_pathPhaseProjectNoise u t).comp continuous_pathPhaseNoiseMatrix).measurable
  have hH : Measurable H := by
    let f (q : (K → ℂ) × X) :=
      (pathPhaseAssembleAmplitude q.1,pathPhaseProjectNoise u t (pathPhaseNoiseMatrix q.2))
    have hf : Measurable f := (continuous_pathPhaseAssembleAmplitude.measurable.comp measurable_fst).prodMk
      (hN.comp measurable_snd)
    change Measurable (fun v : K → ℂ ↦ ∫⁻ x : X, ((fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ×
        PathPhaseMatrix W n ↦ F₀ p.1 p.2) ∘ f) (v,x) ∂ξ)
    exact (hF₀.comp hf).lintegral_prod_right'
  have hProj (x : X) :
      assembleOpen (P*ᵥ((fun p : I ↦ x p.val)-s))=
        pathPhaseLiftMatrix W (pathPhaseAssembleAmplitude (Q*ᵥ(pathPhaseGaussianAmplitude x-a)))+
          (pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)-z • M) := by
    let v : I → ℂ := fun p ↦ x p.val
    have hV : assembleOpen v=pathPhaseMaskSupported (pathPhaseNoiseMatrix x) := rfl
    have hs : assembleOpen s=z • S := by
      apply pathPhase_assembleOpen_supportedValues
      intro p q hpq
      simp [S,pathPhaseAngleShift_supported _ _ _ hpq]
    have ha (x : X) :
        pathPhaseAmplitudeValues (pathPhaseAmplitudePart (assembleOpen ((fun p : I ↦ x p.val)-s)))=
          pathPhaseGaussianAmplitude x-a := by
      funext p
      simp [pathPhaseAmplitudeValues,pathPhaseAmplitudePart,pathPhaseGaussianAmplitude,assembleOpen,p.property,
        s,pathPhaseSupportedValues,Matrix.smul_apply,Matrix.diagonal_apply,smul_eq_mul,a,
        pathPhaseAngleShift_apply,jointAngleBlock_apply]
    have hp := pathPhaseAlignedProjection_eq u t hu ht B hB hRange (v-s)
    change assembleOpen (P*ᵥ(v-s))=_ at hp ⊢
    rw [hp,ha,assembleOpen_sub_supported,hV,hs,pathPhaseProjectNoise_sub_smul,
      pathPhaseProjectNoise_maskSupported,pathPhaseProjectNoise_angleShift]
  let G (x : I → ℂ) := ENNReal.ofReal (‖(assembleOpen (P*ᵥ(x-s))+pathPhaseLiftMatrix W A).det‖^4)
  have hG : Measurable G := by
    unfold G
    have hp : Continuous (fun x : I → ℂ ↦ P*ᵥ(x-s)) :=
      continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
    have hc := ((continuous_assembleOpen (W+2) (n+1)).comp hp).add
      (continuous_const (y:=pathPhaseLiftMatrix W A))
    exact ENNReal.measurable_ofReal.comp (hc.matrix_det.norm.pow 4).measurable
  let F (q : (K → ℂ) × PathPhaseMatrix W n) :=
    F₀ (pathPhaseAssembleAmplitude (Q*ᵥ(q.1-a))) q.2
  have hF : Measurable F := by
    have hm : Continuous (fun v : K → ℂ ↦ Q*ᵥ(v-a)) :=
      continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
    let f (q : (K → ℂ) × PathPhaseMatrix W n) :=
      (pathPhaseAssembleAmplitude (Q*ᵥ(q.1-a)),q.2)
    have hf : Measurable f :=
      ((continuous_pathPhaseAssembleAmplitude.comp hm).measurable.comp measurable_fst).prodMk measurable_snd
    change Measurable ((fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × PathPhaseMatrix W n ↦ F₀ p.1 p.2) ∘ f)
    exact hF₀.comp hf
  have hI : (∫⁻ x,G x ∂μ)=∫⁻ v,H (Q*ᵥ(v-a)) ∂ν := by
    rw [← (measurePreserving_pathPhaseSupportedSample (W:=W) (n:=n) σ).lintegral_comp hG]
    calc
      _=∫⁻ x,F (pathPhaseGaussianAmplitude x,pathPhaseProjectNoise u t (pathPhaseNoiseMatrix x)) ∂ξ := by
        apply lintegral_congr
        intro x
        unfold G F F₀
        rw [hProj,pathPhaseLiftMatrix_add,neg_smul]
        have h (C D N : PathPhaseMatrix W n) :
          C+(N-z • M)+D=D+C+-z • M+N := by rw [neg_smul]; abel
        rw [← neg_smul]
        exact congrArg (fun Mx : PathPhaseMatrix W n ↦ ENNReal.ofReal (‖Mx.det‖^4)) (h _ _ _)
      _=_ := lintegral_pathPhaseGaussianAmplitude_noise σ u t hF
  have hPos : 0≤2*Real.pi*(σ:ℝ) := by positivity
  have hExp (r s : ℝ) :
      ENNReal.ofReal (Real.exp (-(r+s)/(2*(σ:ℝ))))=
        ENNReal.ofReal (Real.exp (-r/(2*(σ:ℝ))))*ENNReal.ofReal (Real.exp (-s/(2*(σ:ℝ)))) := by
    rw [neg_add,add_div,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hEnergy := directionLengthSq_pathPhaseAlignedNormal u t hu ht B hB hRange w hw z
  change directionLengthSq (s-P*ᵥs)=directionLengthSq (a-Q*ᵥa)+E at hEnergy
  have hAmp := lintegral_complexKernelGaussian_shift hσ T
    (pathPhaseAmplitudeBasis_gram_det_ne_zero u t hu ht) a hH
  have hTerm (y : Fin n → ℂ) :
      ENNReal.ofReal (Real.exp (-directionLengthSq (T*ᵥy+a)/(2*(σ:ℝ)))) * H (T*ᵥy)=
        ENNReal.ofReal (Real.exp (-‖pathAmplitudeExpansion u t y+z • Matrix.diagonal w‖^2/(2*(σ:ℝ))))*
        ENNReal.ofReal (pathPhaseDetWeight W σ u t z (A+pathAmplitudeExpansion u t y) w) := by
    rw [pathPhase_directionLengthSq_amplitude]
    have hA' : pathPhaseAssembleAmplitude (T*ᵥy+a)=pathAmplitudeExpansion u t y+z • Matrix.diagonal w := by
      ext i j
      by_cases h : OpenAdjacent i j
      · simp [pathPhaseAssembleAmplitude,h,T,pathPhaseAmplitudeBasis_mulVec,a,pathPhaseAmplitudeValues]
      · have hn : i≠j := fun hh ↦ h (Or.inl hh)
        simp [pathPhaseAssembleAmplitude,h,pathAmplitudeExpansion_supported _ _ _ _ _ h,
          Matrix.diagonal_apply_ne _ hn]
    rw [hA']
    congr 1
    unfold H pathPhaseDetWeight F₀
    rw [pathPhaseAssembleAmplitude_mulVec_basis]
    symm
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_det_pow_pathPhaseProjectNoise (W:=W) σ u t (pathPhaseLiftMatrix W (A+pathAmplitudeExpansion u t y)+(-z) • M) 4) (Filter.Eventually.of_forall fun _ ↦ by positivity)
  have hE : Measurable (fun y : Fin n → ℂ ↦
      ENNReal.ofReal (Real.exp (-directionLengthSq (T*ᵥy+a)/(2*(σ:ℝ))))*H (T*ᵥy)) := by
    have h : Continuous (fun y : Fin n → ℂ ↦ T*ᵥy) := continuous_const.matrix_mulVec continuous_id
    exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_directionLengthSq.measurable.comp (h.add continuous_const).measurable).neg.div_const _))).mul
      (hH.comp h.measurable)
  let d := ENNReal.ofReal (Real.exp (-E/(2*(σ:ℝ))))
  change ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^n)*
      (ENNReal.ofReal (Real.exp (-directionLengthSq (s-P*ᵥs)/(2*(σ:ℝ))))*(∫⁻ x,G x ∂μ))=_
  rw [hI,hEnergy,hExp]
  change _=_
  calc
    _=d*(ENNReal.ofReal (Real.exp (-directionLengthSq (a-Q*ᵥa)/(2*(σ:ℝ))))*
      (ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^Fintype.card (Fin n))*
        ∫⁻ v,H (Q*ᵥ(v-a)) ∂ν)) := by rw [Fintype.card_fin]; unfold d; ac_rfl
    _=ENNReal.ofReal (Tᴴ*T).det.re*
        (d*∫⁻ y, ENNReal.ofReal (Real.exp (-directionLengthSq (T*ᵥy+a)/(2*(σ:ℝ))))*H (T*ᵥy)) := by
      rw [← hAmp]
      ac_rfl
    _=_ := by
      rw [← lintegral_const_mul d hE]
      congr 1
      apply lintegral_congr
      intro y
      change d*(ENNReal.ofReal (Real.exp (-directionLengthSq (T*ᵥy+a)/(2*(σ:ℝ))))*H (T*ᵥy))=_
      rw [hTerm y,hExp]
      unfold d
      ac_rfl

end NHBandPoisson
