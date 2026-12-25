module

public import NHBandPoisson.CrossoverRankOneSchurSpecial
public import NHBandPoisson.CrossoverRankOneSchurPhase
public import NHBandPoisson.CrossoverRankOneHaarWinding
public import NHBandPoisson.CrossoverRankOneSignedRadialDensity
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Integrating the actual redistributed rank-one Schur factors
over exponential radials and Haar phases gives the full signed
winding integral at fixed positive increments. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "P" => Matrix (J × F) (Fin (1*l)) ℂ
local notation "Q" => Matrix (J × F) F ℂ
local notation "Ω" => (J → ℝ) × (J → U)
local notation "E" => GinibrePolarVariable (l+1) 1

def crossoverRankOneMixedSchurRadialAngularIntegrand (k : ℕ) (a z : ℂ) (V : Q) (U₀ : P) (x : Ω) : ℂ :=
  ginibreRingRedistributedIntegrand (fun _ : F ↦ z) (a • (1:M)) V U₀
    (fun i ↦ crossoverRankOneScalarMatrix (x.1 i:ℂ)) x.2 k

def crossoverRankOneSchurRadialAngularIntegrand (k : ℕ) (a : ℂ) (V : Q) (U₀ : P) (x : Ω) : ℂ :=
  crossoverRankOneMixedSchurRadialAngularIntegrand k a a V U₀ x

def crossoverRankOneSchurRadialAngularVariables (x : Ω) : E → ℂ :=
  ginibrePolarPolynomialValues (fun i ↦ crossoverRankOneScalarMatrix (x.1 i:ℂ)*(x.2 i).val)
    (fun i ↦ (x.2 i).valᴴ)

private def crossoverRankOneSchurRadialAngularPolynomial (k : ℕ) (a z : ℂ) (V : Q) (U₀ : P) :
    MvPolynomial E ℂ :=
  ginibreFactoredDeterminantPolynomial
    (ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V U₀ (a • (1:M)))
    (fun _ : F ↦ z)
    (fun i ↦ U₀ᴴ*ginibreRingAmplitudeBlock i*U₀)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) V U₀) ginibreRingOrdinaryWeight k

private theorem crossoverRankOneMixedSchurRadialAngularIntegrand_eq_eval
    (k : ℕ) (a z : ℂ) (V : Q) (U₀ : P) (x : Ω) :
    crossoverRankOneMixedSchurRadialAngularIntegrand k a z V U₀ x =
      MvPolynomial.eval (crossoverRankOneSchurRadialAngularVariables x)
        (crossoverRankOneSchurRadialAngularPolynomial k a z V U₀) :=
  (eval_ginibreFactoredDeterminantPolynomial _ _ _ _ _ _ _ _).symm

private theorem continuous_crossoverRankOneSchurRadialAngularVariables :
    Continuous (crossoverRankOneSchurRadialAngularVariables (l:=l)) := by
  refine continuous_pi fun ⟨s,i,j,k⟩ ↦ ?_
  have hY : Continuous (fun p : Ω ↦ (p.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hX : Continuous (fun p : Ω ↦ crossoverRankOneScalarMatrix (p.1 i:ℂ)) := by
    unfold crossoverRankOneScalarMatrix
    exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).smul continuous_const
  cases s
  · exact (continuous_apply k).comp ((continuous_apply j).comp hY.matrix_conjTranspose)
  · exact (continuous_apply k).comp ((continuous_apply j).comp (hX.matrix_mul hY))

theorem continuous_crossoverRankOneSchurRadialAngularPolynomialEval (P₀ : MvPolynomial E ℂ) :
    Continuous (fun x : Ω ↦ MvPolynomial.eval (crossoverRankOneSchurRadialAngularVariables x) P₀) :=
  (MvPolynomial.continuous_eval _).comp continuous_crossoverRankOneSchurRadialAngularVariables

theorem continuous_crossoverRankOneMixedSchurRadialAngularIntegrand (k : ℕ) (a z : ℂ) (V : Q) (U₀ : P) :
    Continuous (crossoverRankOneMixedSchurRadialAngularIntegrand k a z V U₀) := by
  simp only [funext (crossoverRankOneMixedSchurRadialAngularIntegrand_eq_eval k a z V U₀)]
  exact continuous_crossoverRankOneSchurRadialAngularPolynomialEval _

theorem continuous_crossoverRankOneSchurRadialAngularIntegrand (k : ℕ) (a : ℂ) (V : Q) (U₀ : P) :
    Continuous (crossoverRankOneSchurRadialAngularIntegrand k a V U₀) :=
  continuous_crossoverRankOneMixedSchurRadialAngularIntegrand k a a V U₀

theorem norm_eval_crossoverPolynomial_le {ι : Type*} (p₀ : MvPolynomial ι ℂ)
    (x : ι → ℂ) {C : ℝ} (hC : 1≤C) (hx : ∀ i, ‖x i‖≤C) :
    ‖MvPolynomial.eval x p₀‖≤(∑ p ∈ p₀.support, ‖p₀.coeff p‖)*C^p₀.totalDegree := by
  classical
  rw [MvPolynomial.eval_eq,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  rw [norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [norm_pow]
  calc
    _ ≤ ∏ i ∈ p.support, C^p i := Finset.prod_le_prod₀
      (fun _ _ ↦ by positivity) (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
    _ = C^(p.sum fun _ e ↦ e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ hC (MvPolynomial.le_totalDegree hp)

private theorem integrable_crossoverExpMeasure_one_add_norm_pow {w : ℝ} (hw : 0<w) (k : ℕ) :
    Integrable (fun x : ℝ ↦ (1+‖x‖)^k) (expMeasure w) := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun x ↦ x/w
      invFun := fun x ↦ x*w
      left_inv := fun _ ↦ div_mul_cancel₀ _ hw.ne'
      right_inv := fun _ ↦ mul_div_cancel_right₀ _ hw.ne'
      measurable_toFun := measurable_id.div_const _
      measurable_invFun := measurable_id.mul_const _ }
  have he := measurePreserving_crossoverUnitExpScale hw
  have hPow (j : ℕ) : Integrable (fun x : ℝ ↦ ‖x‖^j) (expMeasure w) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable (fun x : ℝ ↦ ‖x/w‖^j) (expMeasure 1)
    simpa only [norm_div,Real.norm_of_nonneg hw.le,div_pow,norm_pow] using
      (integrable_unitExp_pow j).norm.div_const (w^j)
  simp_rw [add_pow,one_pow,one_mul]
  exact integrable_finsetSum _ (fun j _ ↦ (hPow (k-j)).mul_const _)

set_option maxHeartbeats 1900000 in
theorem integrable_crossoverRankOneSchurRadialAngularPolynomialEval (P₀ : MvPolynomial E ℂ)
    {w : ℝ} (hw : 0<w) :
    Integrable (fun x : Ω ↦ MvPolynomial.eval (crossoverRankOneSchurRadialAngularVariables x) P₀)
      ((Measure.pi (fun _ : J ↦ expMeasure w)).prod
        (Measure.pi (fun _ : J ↦ complexUnitaryHaar F))) := by
  let ν := Measure.pi (fun _ : J ↦ expMeasure w)
  let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
  let C := ∑ p ∈ P₀.support, ‖P₀.coeff p‖
  let B (r : J → ℝ) := ∏ i : J, (1+‖r i‖)
  let : IsProbabilityMeasure (expMeasure w) := isProbabilityMeasure_expMeasure hw
  have hB (r : J → ℝ) : 1≤B r := Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (norm_nonneg _)
  have hVar (x : Ω) (i : E) : ‖crossoverRankOneSchurRadialAngularVariables x i‖≤B x.1 := by
    obtain ⟨s,i,j,k⟩ := i
    have hj : j=0 := Subsingleton.elim _ _
    have hk : k=0 := Subsingleton.elim _ _
    subst j
    subst k
    have hY := norm_ginibreRankOneUnitary_entry (x.2 i)
    cases s
    · change ‖(x.2 i).valᴴ 0 0‖≤B x.1
      rw [Matrix.conjTranspose_apply,norm_star,hY]
      exact hB _
    · change ‖(crossoverRankOneScalarMatrix (x.1 i:ℂ)*(x.2 i).val) 0 0‖≤B x.1
      simp only [crossoverRankOneScalarMatrix,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply,smul_eq_mul,
        norm_mul,Complex.norm_real,hY,mul_one]
      have hOthers : 1≤∏ j ∈ (Finset.univ : Finset J).erase i, (1+‖x.1 j‖) :=
        Finset.one_le_prod₀ (fun _ _ ↦ le_add_of_nonneg_right (norm_nonneg _))
      have hSite : 1+‖x.1 i‖≤B x.1 := by
        unfold B
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        exact le_mul_of_one_le_left (by positivity) hOthers
      exact (le_add_of_nonneg_left zero_le_one).trans hSite
  have hI : Integrable (fun r ↦ B r ^ P₀.totalDegree) ν := by
    unfold B
    simp_rw [← Finset.prod_pow]
    exact Integrable.fintype_prod fun _ ↦ integrable_crossoverExpMeasure_one_add_norm_pow hw _
  have hI' : Integrable (fun x : Ω ↦ C*B x.1^P₀.totalDegree) (ν.prod μ) :=
    (hI.const_mul C).comp_fst μ
  apply hI'.mono' (continuous_crossoverRankOneSchurRadialAngularPolynomialEval P₀).aestronglyMeasurable
  exact ae_of_all _ fun x ↦ norm_eval_crossoverPolynomial_le P₀ _ (hB _) (hVar x)

theorem integrable_crossoverRankOneMixedSchurRadialAngularIntegrand (k : ℕ) (a z : ℂ) (V : Q) (U₀ : P)
    {w : ℝ} (hw : 0<w) :
    Integrable (crossoverRankOneMixedSchurRadialAngularIntegrand k a z V U₀)
      ((Measure.pi (fun _ : J ↦ expMeasure w)).prod
        (Measure.pi (fun _ : J ↦ complexUnitaryHaar F))) := by
  simpa only [← funext (crossoverRankOneMixedSchurRadialAngularIntegrand_eq_eval k a z V U₀)] using
    integrable_crossoverRankOneSchurRadialAngularPolynomialEval
      (crossoverRankOneSchurRadialAngularPolynomial k a z V U₀) hw

theorem integrable_crossoverRankOneSchurRadialAngularIntegrand (k : ℕ) (a : ℂ) (V : Q) (U₀ : P)
    {w : ℝ} (hw : 0<w) :
    Integrable (crossoverRankOneSchurRadialAngularIntegrand k a V U₀)
      ((Measure.pi (fun _ : J ↦ expMeasure w)).prod
        (Measure.pi (fun _ : J ↦ complexUnitaryHaar F))) :=
  integrable_crossoverRankOneMixedSchurRadialAngularIntegrand k a a V U₀ hw

set_option maxHeartbeats 2300000 in
theorem integral_crossoverRankOneMixedSchurRadialAngular_eq_windings (hL : 3≤l+1)
    (b : J → ℝ) (hb : (∑ i,b i)=0) (U₀ : P) (hU : U₀ᴴ*U₀=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
      U₀*U₀ᴴ+V*Vᴴ=1) (k : ℕ) (a w : ℂ) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
    let ν := Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    ∃ Q₀ : Matrix (((F × F) × Fin l) ⊕ (F × F)) ((F × F) × Fin l) ℂ,
    Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup _ ℂ ∧
    (∫ r : J → ℝ, ∫ Y : J → U,
      crossoverRankOneMixedSchurRadialAngularIntegrand k a w V U₀ (r,Y) ∂μ ∂ν) =
      ((2*Real.pi)⁻¹)^l * ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
        ∫ z in crossoverRankOneOpenWindingChart m,
          let y := crossoverRankOneRealWindingArray m z
          ∫ r : J → ℝ, (∏ i,
              (((‖w‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor
                (y ((finRotate (l+1)).symm i)) (y i)*(r i:ℂ))^k)*
            crossoverRankOneMixedSiteDeterminant b y a w Q₀ (fun i ↦ (r i:ℂ)) ∂ν := by
  intro V ν μ
  obtain ⟨Q₀,hQ₀,hSpecial⟩ := exists_crossoverRankOneSchurSpecialFactor_eq_mixedSiteDeterminant hL b hb U₀ hU hP
  refine ⟨Q₀,hQ₀,?_⟩
  let G := crossoverRankOneMixedSchurRadialAngularIntegrand k a w V U₀
  let A (Y : J → U) := ∫ r : J → ℝ, G (r,Y) ∂ν
  have hw : 0<(k+1:ℝ) := by positivity
  let : IsProbabilityMeasure (expMeasure (k+1:ℝ)) := isProbabilityMeasure_expMeasure hw
  have hG : Integrable G (ν.prod μ) := integrable_crossoverRankOneMixedSchurRadialAngularIntegrand k a w V U₀ hw
  have hC : Continuous G := continuous_crossoverRankOneMixedSchurRadialAngularIntegrand k a w V U₀
  have hI : Integrable A μ := hG.integral_prod_right
  have hA : Measurable A := (hC.measurable.stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable
  have hInv (u : U) (Y : J → U) : A (fun i ↦ u*Y i)=A Y := by
    apply integral_congr_ae (ae_of_all _ ?_)
    intro r
    exact ginibreRingRedistributedIntegrand_rankOne_phaseInvariant _ _ _ _ _ _ k u
  change (∫ r, ∫ Y, G (r,Y) ∂μ ∂ν)=_
  rw [integral_integral (f:=fun r Y ↦ G (r,Y)) hG,integral_prod_symm G hG]
  change (∫ Y, A Y ∂μ)=_
  rw [integral_crossoverRankOneHaarFrame_eq_windings A hInv hI hA]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply integral_congr_ae (ae_of_all _ ?_)
  intro z
  let y := crossoverRankOneRealWindingArray m z
  have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := sum_crossoverRankOneRealWindingArray m z
  unfold A
  apply integral_congr_ae (ae_of_all _ ?_)
  intro r
  have hF : G (r,crossoverRankOneAngularFrame y)=
      ginibreRingSpecialRadialFactor (fun _ : F ↦ w) (a • (1:M)) V U₀
        (fun i ↦ crossoverRankOneScalarMatrix (r i:ℂ)) (crossoverRankOneAngularFrame y) *
        ∏ i, (ginibreRingOrdinaryRedistributedFactor (fun _ : F ↦ w)
          (fun j ↦ crossoverRankOneScalarMatrix (r j:ℂ)) (crossoverRankOneAngularFrame y) i)^k := rfl
  rw [hF,hSpecial y (fun i ↦ (r i:ℂ)) a w]
  simp only [crossoverRankOneOrdinaryRedistributedFactor_eq hL w r y m hy]
  exact mul_comm _ _

theorem integral_crossoverRankOneSchurRadialAngular_eq_signedWindings (hL : 3≤l+1)
    (b : J → ℝ) (hb : (∑ i,b i)=0) (U₀ : P) (hU : U₀ᴴ*U₀=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
      U₀*U₀ᴴ+V*Vᴴ=1) (k : ℕ) (a : ℂ) :
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (crossoverRankOneSchurHeights b)
    let ν := Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))
    let μ := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    (∫ r : J → ℝ, ∫ Y : J → U, crossoverRankOneSchurRadialAngularIntegrand k a V U₀ (r,Y) ∂μ ∂ν) =
      ((2*Real.pi)⁻¹)^l * ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
        ∫ z in crossoverRankOneOpenWindingChart m,
          crossoverRankOneSignedRadialIntegral k a b (crossoverRankOneRealWindingArray m z) := by
  intro V ν μ
  obtain ⟨Q₀,hQ₀,h⟩ := integral_crossoverRankOneMixedSchurRadialAngular_eq_windings hL b hb U₀ hU hP k a a
  unfold crossoverRankOneSchurRadialAngularIntegrand
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply integral_congr_ae (ae_of_all _ ?_)
  intro z
  let y := crossoverRankOneRealWindingArray m z
  have hy : (∑ i,y i)=2*Real.pi*(m:ℝ) := sum_crossoverRankOneRealWindingArray m z
  rw [crossoverRankOneSignedRadialIntegral_eq_physical b y m hy Q₀ hQ₀ k a,
    crossoverRankOnePhysicalRegularRadialIntegral_eq_integral_full]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro r
  simp [crossoverRankOneMixedSiteDeterminant,crossoverScalarSourceShift,
    crossoverRankOnePhysicalRadialIntegrand,crossoverRankOneSiteDeterminant]
  rfl

end NHBandPoisson
