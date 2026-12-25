module

public import NHBandPoisson.GaussianPencilFullRootCount
public import NHBandPoisson.BandPencilPoles

/-! The resampling comparison counts all physical companions,
including the deterministic common roots of the row pencil. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Polynomial BigOperators ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

noncomputable def bandPencilFullRootCount (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (z u : ℂ) (r : ℝ) (p : ℂ × (J → ℂ)) : ℝ≥0∞ :=
  (({w : ℂ | w∈ball u r ∧ w≠z ∧ bandPencilValue A i e p.1 p.2 w=0}:Set ℂ).encard:ℝ≥0∞)

theorem measurable_bandPencilFullRootCount (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (z u : ℂ) (r : ℝ) :
    Measurable (bandPencilFullRootCount A i e z u r) := by
  let X := ℂ × (J → ℂ)
  let F (p : X × ℂ) := bandPencilValue A i e p.1.1 p.1.2 p.2
  let G (p : X × ℂ) := min (r-dist p.2 u) ‖p.2-z‖
  have hF : Continuous F := by
    have hA (j : J) : Continuous (fun w ↦ rowDetCoefficient A i e w j) :=
      continuousOn_univ.mp (analyticOnNhd_rowDetCoefficient A i e j).continuousOn
    have hD : Continuous (fun w ↦ (shiftedDetPolynomial A).eval w) :=
      continuousOn_univ.mp (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (shiftedDetPolynomial A)).continuousOn
    have hS : Continuous (fun p : X × ℂ ↦ ∑ j, rowDetCoefficient A i e p.2 j*p.1.2 j) :=
      continuous_finsetSum _ (fun j _ ↦ ((hA j).comp continuous_snd).mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst)))
    exact hS.add ((continuous_fst.comp continuous_fst).mul (hD.comp continuous_snd))
  have hG : Continuous G := (continuous_const.sub (continuous_snd.dist continuous_const)).min
    ((continuous_snd.sub continuous_const).norm)
  have hE := measurable_encard_of_continuous_equation (closedBall u r) (isCompact_closedBall u r) hF hG
  have hs (p : X) : {w : ℂ | w∈closedBall u r ∧ F (p,w)=0 ∧ 0<G (p,w)} =
      {w : ℂ | w∈ball u r ∧ w≠z ∧ bandPencilValue A i e p.1 p.2 w=0} := by
    ext w
    simp only [mem_setOf_eq,F,G,lt_min_iff,sub_pos,norm_pos_iff,sub_ne_zero]
    constructor
    · rintro ⟨_,hEq,hw,hz⟩
      exact ⟨mem_ball.mpr hw,hz,hEq⟩
    · rintro ⟨hw,hz,hEq⟩
      exact ⟨ball_subset_closedBall hw,hEq,mem_ball.mp hw,hz⟩
  simp_rw [hs] at hE
  exact (Measurable.of_discrete (f := ENat.toENNReal)).comp hE

private theorem exists_bandPencilRegressedCoefficient_polynomial (A : BandMatrix W ℓ) (i : Site W ℓ)
    (e : J ↪ Site W ℓ) (b : J → ℂ) (j : J) :
    ∃ q : ℂ[X], ∀ w, q.eval w=bandPencilRegressedCoefficients A i e b w j := by
  let Q (k : J) := rowReplacementDetPolynomial A i (Pi.single (e k) 1)
  let d : ℂ := ((∑ k, ‖b k‖^2:ℝ):ℂ)
  refine ⟨Q j-(∑ k, Q k*Polynomial.C (conj (b k)))*Polynomial.C (d⁻¹*b j),?_⟩
  intro w
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_finset_sum,
    Polynomial.eval_C,bandPencilRegressedCoefficients,bandPencilPinCoefficient,rowDetCoefficient]
  unfold d Q
  rw [div_eq_mul_inv]
  ring

set_option maxHeartbeats 1600000 in
theorem bandPencil_controls_physical_fullRootCount [DecidableEq J] {σ : ℝ≥0} (hσ : 0<σ)
    (A : BandMatrix W ℓ) (i : Site W ℓ) (e : J ↪ Site W ℓ) (z u : ℂ) (r : ℝ)
    (hz : (principalMinor (shiftedBandMatrix A z) i).det≠0)
    (hb : ∃ j, pinnedRowCandidate A z i (e j)≠0)
    (hSep : let b (j : J) := pinnedRowCandidate A z i (e j)
      ∀ᵐ x ∂Measure.pi (fun _ : J ↦ circularGaussian σ),
        (addGaussianRow A i e (gaussianRowAtAction b z x)).charpoly.Separable) :
    let b (j : J) := pinnedRowCandidate A z i (e j)
    let μ := Measure.pi (fun _ : J ↦ circularGaussian σ)
    ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(gaussianRowActionVariance σ b:ℝ))))*
      (∫⁻ x, bandPencilFullRootCount A i e z u r (1,gaussianRowAtAction b z x) ∂μ)≤
      4*∫⁻ q, bandPencilFullRootCount A i e z u r (gaussianPencilRow b z q) ∂μ.prod μ := by
  classical
  intro b μ
  let a := bandPencilRegressedCoefficients A i e b
  let m := bandPencilRegressedMean A i e b z
  let G := bandPencilFullRootCount A i e z u r
  have hG : Measurable G := measurable_bandPencilFullRootCount A i e z u r
  have hGcount (c : ℂ) (x : J → ℂ) :
      G (c,gaussianRowAtAction b (c*z) x)=((affineRootsAwayFromPin a m c z u r x).encard:ℝ≥0∞) := by
    unfold G bandPencilFullRootCount affineRootsAwayFromPin
    simp_rw [bandPencilValue_atAction]
    rfl
  have hSimple : ∀ᵐ x ∂μ, ∀ w∈affineRootsAwayFromPin a m 1 z u r x,
      gaussianRowAction (fun j ↦ deriv (fun v ↦ a v j) w) x+1*deriv m w≠0 := by
    filter_upwards [hSep] with x hx w hw
    let P := shiftedDetPolynomial (addGaussianRow A i e (gaussianRowAtAction b z x))
    have hP : P.Separable := shiftedDetPolynomial_separable_of_charpoly _ hx
    have hEq (v : ℂ) : P.eval v = gaussianRowAction (a v) x+1*m v := by
      have he := bandPencilValue_atAction A i e b x 1 z v
      rw [one_mul,bandPencilValue_one,← eval_shiftedDetPolynomial] at he
      exact he
    have hRoot : P.eval w=0 := (hEq w).trans hw.2.2
    have hd : P.derivative.eval w≠0 := by
      have he := hP.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := w)
        (by simpa only [Polynomial.eval₂_id] using hRoot)
      simpa only [Polynomial.eval₂_id] using he
    have he := deriv_affineGaussianValue a m 1 x w
      (fun j ↦ analyticOnNhd_bandPencilRegressedCoefficients A i e b j w (mem_univ _))
      (analyticOnNhd_bandPencilRegressedMean A i e b z w (mem_univ _))
    rw [← funext hEq,(P.hasDerivAt w).deriv] at he
    exact he ▸ hd
  have hMain (j : J) (hCommon : ∀ᵐ x ∂μ, ∀ w, a w j=0 →
        (gaussianRowAction (a w) x+1*m w=0 ↔ (∀ k, a w k=0) ∧ m w=0)) : _ :=
    gaussianPencil_controls_expected_fullRootCount hσ b hb z a m
      (analyticOnNhd_bandPencilRegressedCoefficients A i e b)
      (analyticOnNhd_bandPencilRegressedMean A i e b z) u r j
      (bandPencilRegressedCoefficients_zero_at_pin A i e z j hz hb)
      (measurable_bandPencilRegularRootCount A i e b j u r) hG
      (fun c x ↦ bandPencilRegularRootCount_atAction A i e b x j u z r c) hGcount hCommon hSimple
  by_cases h : ∃ j : J, ∃ w : ℂ, a w j≠0
  · obtain ⟨j,w,hw⟩ := h
    obtain ⟨q,hq⟩ := exists_bandPencilRegressedCoefficient_polynomial A i e b j
    have hEq (v : ℂ) : q.eval v=a v j := hq v
    have hq₀ : q≠0 := fun h ↦ hw (by rw [← hEq w,h,Polynomial.eval_zero])
    have hs : {v | a v j=0}.Finite := by
      convert Polynomial.finite_setOfPred_isRoot hq₀ using 1
      ext v
      simp only [mem_setOf_eq,Polynomial.IsRoot,hEq]
    exact hMain j (ae_gaussianAffine_root_iff_common_at_coefficientZeros hσ a m j hs 1 one_ne_zero)
  · obtain ⟨j,_⟩ := hb
    push Not at h
    exact hMain j (Eventually.of_forall fun x v _ ↦ by simp [gaussianRowAction,h])

end NHBandPoisson
