module

public import NHBandPoisson.CrossoverGaussianRowPathProjection
public import NHBandPoisson.CrossoverWeightedGaussianPathFreezing
public import NHBandPoisson.EuclideanGaussianReindex
public import Mathlib.Algebra.Order.Chebyshev

/-! Matrix-weighted Gaussian prefixes satisfy a fourth-moment maximum
bound uniform in the number of sites. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {L : ℕ}
local notation "V[" i "]" => EuclideanSpace ℝ i
local notation "P[" i "]" => C(unitInterval,V[i])
local notation "W[" l "]" => (Fin l→Matrix A B ℝ)

def crossoverGaussianBlockPrefixMatrix (b : W[L]) : C(unitInterval,Matrix A (Fin L×B) ℝ) :=
  ⟨fun t a i ↦ b i.1 a i.2*quadraticRingPrefixWeight L (t:ℝ) i.1,
    continuous_matrix fun _ i ↦ continuous_const.mul
      ((continuous_quadraticRingPrefixWeight L i.1).comp continuous_subtype_val)⟩

def crossoverGaussianBlockPrefixPath (b : W[L]) : V[Fin L×B] →L[ℝ] P[A] :=
  crossoverGaussianRowDriverPath (crossoverGaussianBlockPrefixMatrix b)

theorem crossoverGaussianBlockPrefixPath_apply (b : W[L]) (z : V[Fin L×B]) (t : unitInterval)
    (a : A) :
    crossoverGaussianBlockPrefixPath b z t a =
      ∑ j : B,gaussianWeightedPrefixPath (fun i ↦ b i a j)
        (euclideanCoordinateReadout (fun i ↦ (i,j)) z) t := by
  change (crossoverGaussianBlockPrefixMatrix b t *ᵥ z.ofLp) a=_
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,gaussianWeightedPrefixPath_apply,
    euclideanCoordinateReadout_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change (b i a j*quadraticRingPrefixWeight L (t:ℝ) i)*z (i,j) =
    z (i,j)*(b i a j*quadraticRingPrefixWeight L (t:ℝ) i)
  exact mul_comm _ _

theorem norm_crossoverGaussianBlockPrefixPath_le (b : W[L]) (z : V[Fin L×B]) :
    ‖crossoverGaussianBlockPrefixPath b z‖ ≤
      ∑ p : A×B, ‖gaussianWeightedPrefixPath (fun i ↦ b i p.1 p.2)
        (euclideanCoordinateReadout (fun i ↦ (i,p.2)) z)‖ := by
  let F (p : A×B) : C(unitInterval,ℝ) := gaussianWeightedPrefixPath (fun i ↦ b i p.1 p.2)
    (euclideanCoordinateReadout (fun i ↦ (i,p.2)) z)
  let D := crossoverGaussianBlockPrefixPath b z
  change ‖D‖≤∑ p : A×B,‖F p‖
  refine (ContinuousMap.norm_le D (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun t ↦ ?_
  have hCoord (a : A) : |D t a|≤∑ j : B,‖F (a,j)‖ := by
    rw [crossoverGaussianBlockPrefixPath_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Real.norm_eq_abs _).le.trans (ContinuousMap.norm_coe_le_norm (F (a,j)) t))
  have h₁ : ‖D t‖^2≤(∑ a : A,|D t a|)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun a ↦ |D t a|) (fun _ _ ↦ abs_nonneg _)
  rw [Fintype.sum_prod_type]
  exact (le_of_sq_le_sq h₁ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
    (Finset.sum_le_sum fun a _ ↦ hCoord a)

theorem crossoverGaussianBlockPrefixPath_sub_weights (b c : W[L]) (z : V[Fin L×B]) :
    crossoverGaussianBlockPrefixPath (b-c) z=
      crossoverGaussianBlockPrefixPath b z-crossoverGaussianBlockPrefixPath c z := by
  ext t a
  simp only [ContinuousMap.sub_apply,PiLp.sub_apply,crossoverGaussianBlockPrefixPath_apply,
    gaussianWeightedPrefixPath_apply,Pi.sub_apply,Matrix.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]

private theorem crossover_nonneg_sum_fourth_le {I : Type*} [Fintype I]
    (f : I→ℝ) :
    (∑ i,f i)^4≤(Fintype.card I:ℝ)^3*∑ i,(f i)^4 := by
  have h₁ : (∑ i,f i)^2≤(Fintype.card I:ℝ)*∑ i,(f i)^2 := by
    simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=f)
  have hPow (x : ℝ) : (x^2)^2=x^4 := by ring
  have h₂ : (∑ i,f i^2)^2≤(Fintype.card I:ℝ)*∑ i,(f i)^4 := by
    calc
      _ ≤ (Fintype.card I:ℝ)*∑ i,(f i^2)^2 := by
        simpa only [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i ↦ f i^2)
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hPow (f i)
  calc
    (∑ i,f i)^4 = ((∑ i,f i)^2)^2 := by ring
    _ ≤ ((Fintype.card I:ℝ)*∑ i,f i^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = (Fintype.card I:ℝ)^2*(∑ i,f i^2)^2 := by rw [mul_pow]
    _ ≤ (Fintype.card I:ℝ)^2*((Fintype.card I:ℝ)*∑ i,(f i)^4) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 7800000 in
theorem exists_integral_norm_crossoverGaussianBlockPrefixPath_fourth_le (A B : Type*)
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    ∃ C>0,∀ {L : ℕ} {v : ℝ≥0} {S : Matrix (Fin L×B) (Fin L×B) ℝ},
      S.PosSemidef → ((v:ℝ) • 1-S).PosSemidef → ∀ (b : Fin L→Matrix A B ℝ) {M σ : ℝ},
      0≤M → (∀ i a j,|b i a j|≤M) → 0<σ → (v:ℝ)*M^2*(L:ℝ)≤σ^2 →
      let μ := multivariateGaussian 0 S
      let F (z : V[Fin L×B]) := ‖crossoverGaussianBlockPrefixPath b z‖^4
      Integrable F μ ∧ (∫ z,F z ∂μ)≤C*σ^4 := by
  obtain ⟨K,hK,H⟩ := exists_integral_norm_gaussianWeightedPrefixPath_evenPow_le 2
  let d := (Fintype.card (A×B):ℝ)
  refine ⟨(1+d^4)*K,by positivity,?_⟩
  intro L v S hS hCov b M σ hM hb hσ hSigma μ F
  let X (j : B) := euclideanCoordinateReadout (fun i : Fin L ↦ (i,j))
  let U (p : A×B) (z : V[Fin L×B]) := ‖gaussianWeightedPrefixPath (fun i ↦ b i p.1 p.2) (X p.2 z)‖^4
  have hU (p : A×B) : Integrable (U p) μ ∧ (∫ z,U p z ∂μ)≤K*σ^4 := by
    let f (i : Fin L) := (i,p.2)
    let q := S.submatrix f f
    have hEq : ((v:ℝ) • (1:Matrix (Fin L×B) (Fin L×B) ℝ)-S).submatrix f f =
        (v:ℝ) • 1-q := by
      ext i j
      simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,
        Matrix.one_apply,Prod.mk.injEq,q,f,and_true]
    have hQ : ((v:ℝ) • 1-q).PosSemidef := hEq ▸ hCov.submatrix f
    have hLaw := measurePreserving_euclideanCoordinateReadout_multivariateGaussian f 0 hS
    rw [map_zero] at hLaw
    have h := H (hS.submatrix f) hQ (fun i ↦ b i p.1 p.2) hM (fun i ↦ hb i p.1 p.2) hσ hSigma
    let T (x : V[Fin L]) := ‖gaussianWeightedPrefixPath (fun i ↦ b i p.1 p.2) x‖^4
    have hTI : Integrable T (μ.map (X p.2)) := hLaw.map_eq.symm ▸ h.1
    refine ⟨hTI.comp_measurable (X p.2).continuous.measurable,?_⟩
    change (∫ z,T (X p.2 z) ∂μ)≤_
    rw [← integral_map (X p.2).continuous.measurable.aemeasurable hTI.aestronglyMeasurable,hLaw.map_eq]
    exact h.2
  let G (z : V[Fin L×B]) := d^3*∑ p : A×B,U p z
  have hG : Integrable G μ := (integrable_finsetSum _ fun p _ ↦ (hU p).1).const_mul _
  have hBound (z : V[Fin L×B]) : F z≤G z :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverGaussianBlockPrefixPath_le b z) 4).trans
      (crossover_nonneg_sum_fourth_le _)
  have hI : Integrable F μ := hG.mono'
    (((crossoverGaussianBlockPrefixPath b).continuous.norm.pow _).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (show 0≤F z from pow_nonneg (norm_nonneg _) _)]
      exact hBound z)
  refine ⟨hI,(integral_mono hI hG hBound).trans ?_⟩
  unfold G
  rw [integral_const_mul,integral_finsetSum _ fun p _ ↦ (hU p).1]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ (hU p).2) (by positivity)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold d
  nlinarith only [mul_nonneg hK.le (pow_nonneg (by positivity : 0≤σ) 4)]

set_option maxHeartbeats 4300000 in
theorem continuous_crossoverGaussianBlockPrefixPath_joint :
    Continuous (fun x : W[L]×V[Fin L×B] ↦ crossoverGaussianBlockPrefixPath x.1 x.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let D := (W[L]×V[Fin L×B])×unitInterval
  have hA : Continuous (fun x : D ↦ crossoverGaussianBlockPrefixMatrix x.1.1 x.2) := by
    apply continuous_matrix
    intro a i
    change Continuous (fun x : D ↦ x.1.1 i.1 a i.2*quadraticRingPrefixWeight L (x.2:ℝ) i.1)
    have h : Continuous (fun x : D ↦ x.1.1 i.1 a i.2) := by fun_prop
    exact h.mul ((continuous_quadraticRingPrefixWeight L i.1).comp
      (continuous_subtype_val.comp continuous_snd))
  exact continuous_gaussianMatrixReadout_joint.comp (hA.prodMk continuous_fst.snd)

set_option maxHeartbeats 8300000 in
theorem exists_crossoverGaussianBlockPrefixPath_freezing_fourth (A B : Type*)
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    ∃ C>0,∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ {L : ℕ} {v : ℝ≥0} {S : Matrix (Fin L×B) (Fin L×B) ℝ},
      S.PosSemidef → ((v:ℝ) • 1-S).PosSemidef →
      ∀ (b c : Ω→Fin L→Matrix A B ℝ), Measurable b → Measurable c →
      ∀ {ε σ : ℝ}, 0≤ε → 0<σ → (v:ℝ)*ε^2*(L:ℝ)≤σ^2 →
      (∀ᵐ x ∂μ,∀ i a j,|b x i a j-c x i a j|≤ε) →
      let ν := multivariateGaussian 0 S
      let F (x : Ω×V[Fin L×B]) :=
        ‖crossoverGaussianBlockPrefixPath (b x.1) x.2-
          crossoverGaussianBlockPrefixPath (c x.1) x.2‖^4
      Integrable F (μ.prod ν) ∧ (∫ x,F x ∂μ.prod ν)≤C*σ^4 := by
  obtain ⟨C,hC,H⟩ := exists_integral_norm_crossoverGaussianBlockPrefixPath_fourth_le A B
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ L v S hS hCov b c hb hc ε σ hε hσ hBounds hApprox ν F
  let d (x : Ω) := b x-c x
  let G (x : Ω×V[Fin L×B]) := ‖crossoverGaussianBlockPrefixPath (d x.1) x.2‖^4
  have hd : Measurable d := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.of_eval_matrix
    intro a j
    exact (((measurable_pi_apply i).comp hb).eval_matrix (i:=a) (j:=j)).sub
      (((measurable_pi_apply i).comp hc).eval_matrix (i:=a) (j:=j))
  have hJoint : Continuous (fun x : (Fin L→Matrix A B ℝ)×V[Fin L×B] ↦
      crossoverGaussianBlockPrefixPath x.1 x.2) :=
    continuous_crossoverGaussianBlockPrefixPath_joint
  let _ : OpensMeasurableSpace (Fin L→Matrix A B ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (Fin L→A→B→ℝ))
  have hG : Measurable G := (hJoint.measurable.comp
    ((hd.comp measurable_fst).prodMk measurable_snd)).norm.pow_const _
  have hSlice : ∀ᵐ x ∂μ, Integrable (fun y ↦ G (x,y)) ν ∧
      (∫ y,G (x,y) ∂ν)≤C*σ^4 := by
    filter_upwards [hApprox] with x hx
    exact H hS hCov (d x) hε hx hσ hBounds
  have hEq : F=G := by
    funext x
    exact congrArg (fun u : P[A] ↦ ‖u‖^4)
      (crossoverGaussianBlockPrefixPath_sub_weights (b x.1) (c x.1) x.2).symm
  rw [hEq]
  exact integrable_prod_of_nonnegative_slice_bound μ ν hG (fun _ ↦ by unfold G; positivity) hSlice

end NHBandPoisson
