module

public import NHBandPoisson.CrossoverRankOneFiniteNormalMinor
public import NHBandPoisson.CrossoverRankOneReferenceTightness
public import NHBandPoisson.CyclicGaussianBridgeCoupling
public import NHBandPoisson.QuadraticRingPathExponentialMoments

/-! The positive rank-one reference mass is the normalized exponential
of the pinned Gaussian prefix path. Its reciprocal spatial mean has
uniform moments of every fixed order when the aspect ratio is bounded. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology ProbabilityTheory Matrix

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneScalarReference (q W : ℝ) (x : J → ℝ) : J → ℝ :=
  crossoverRankOneReferenceIncrement
    (crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight q (l+1))) W true (x,x)

theorem sum_crossoverRankOneScalarReference (q W : ℝ) (x : J → ℝ) :
    (∑ i, crossoverRankOneScalarReference q W x i)=0 :=
  sum_crossoverRankOneReferenceIncrement_pinned_zero _ _ _ _

theorem ringIncrementPathReadout_crossoverRankOneScalarReference
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    (hW : 0<W) (hL : 2≤l+1) (x : J → ℝ) :
    ringIncrementPathReadout (l+1) 1
      ⟨crossoverRankOneScalarReference q W x,sum_crossoverRankOneScalarReference q W x⟩ =
      Real.sqrt (((l+1:ℕ):ℝ)/W) •
        ringCyclicGaussianPathSample (crossoverScalarARScale q) (crossoverScalarARParameter q) l x := by
  let κ := crossoverScalarARScale q
  let r := crossoverScalarARParameter q
  let g := (cyclicInnovationMatrix r (l+1))⁻¹ *ᵥ x
  let c := (Real.sqrt κ)⁻¹
  let f := crossoverFilteredInnovation (finRotate (l+1)).symm (Finset.range (l+1))
    (crossoverScalarARWeight q (l+1)) x
  have hF : f=c • g := by
    unfold f
    rw [← crossoverScalarAR_innovation_mulVec_eq_filtered hq hδ hδ₁ hBulk hL x]
    unfold cyclicGaussianInnovationMatrix
    rw [one_mul,Matrix.smul_mulVec]
  let d := (∑ i, f i)/((l+1:ℕ):ℝ)
  have hP (i : J) : crossoverRankOneScalarReference q W x i=(f i-d)/Real.sqrt W := by
    unfold crossoverRankOneScalarReference crossoverRankOneReferenceIncrement
    rw [ite_eq_left (show true=true from rfl),crossoverFilteredInnovation_pinned_eq]
  ext t
  rw [ringIncrementPathReadout,quadraticRingInterpolatedPath_apply]
  simp only [one_mul,ContinuousMap.smul_apply,smul_eq_mul,ringCyclicGaussianPathSample,
    ringIidGaussianPathSample,quadraticRingInterpolatedPath_apply]
  let w (i : J) := quadraticRingCenteredPrefixWeight (l+1) (t:ℝ) i
  change (∑ i, crossoverRankOneScalarReference q W x i*w i) =
    Real.sqrt (((l+1:ℕ):ℝ)/W)*(c*((Real.sqrt ((l+1:ℕ):ℝ))⁻¹*∑ i, g i*w i))
  have hSum : (∑ i, w i)=0 := sum_quadraticRingCenteredPrefixWeight _ t.property
  simp_rw [hP,div_eq_inv_mul,mul_assoc (Real.sqrt W)⁻¹,← Finset.mul_sum,sub_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum _ _ d,hSum,mul_zero,sub_zero,hF,Pi.smul_apply,smul_eq_mul,
    mul_assoc c,← Finset.mul_sum]
  have hℓ : 0<((l+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos l
  rw [mul_comm W⁻¹,← div_eq_mul_inv,Real.sqrt_div hℓ.le]
  field_simp [(Real.sqrt_pos.mpr hℓ).ne',(Real.sqrt_pos.mpr hW).ne']

theorem crossoverRankOnePhysicalReciprocalJacobian_le_exp (b : RingIncrements (l+1)) :
    crossoverRankOnePhysicalReciprocalJacobian b.val ≤
      Real.exp (2*‖ringIncrementPathReadout (l+1) 1 b‖) := by
  let P := ringIncrementPathReadout (l+1) 1 b
  let L : ℝ := ((l+1:ℕ):ℝ)
  let B := (∑ j, Real.exp (cyclicPrefixValues b.val j))/L
  have hL : 0<L := by unfold L; positivity
  have hPref (i : J) : |cyclicPrefixValues b.val i|≤‖P‖ := by
    rw [cyclicPrefixValues_eq_sum_prefixBonds,
      ← show P (quadraticRingSiteTime i)=∑ j ∈ prefixBonds i,b.val j by
        simp only [P,ringIncrementPathReadout_at_site,one_mul]]
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm P (quadraticRingSiteTime i)
  have hAvg {v : J → ℝ} {C : ℝ} (hv : ∀ i, v i≤C) :
      (∑ i,v i)/L≤C := by
    apply (div_le_iff₀ hL).mpr
    exact (Finset.sum_le_sum fun i _ ↦ hv i).trans_eq (by simp [L,mul_comm])
  have hB : B≤Real.exp ‖P‖ :=
    hAvg fun i ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hPref i))
  have hInv (i : J) : (crossoverRankOnePhysicalMass b.val i)⁻¹≤Real.exp ‖P‖*Real.exp ‖P‖ := by
    change (Real.exp (cyclicPrefixValues b.val i)/B)⁻¹≤_
    rw [inv_div,div_eq_mul_inv,← Real.exp_neg]
    exact mul_le_mul hB (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hPref i)))
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  rw [two_mul,Real.exp_add]
  exact hAvg hInv

theorem continuous_crossoverRankOneScalarReference (q W : ℝ) :
    Continuous (crossoverRankOneScalarReference (l:=l) q W) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : J → ℝ ↦ crossoverFilteredInnovation (finRotate (l+1)).symm
    (Finset.range (l+1)) (crossoverPinnedScalarFilter (l+1) (crossoverScalarARWeight q (l+1))) x i /
      Real.sqrt W)
  unfold crossoverFilteredInnovation
  fun_prop

theorem continuous_crossoverRankOnePhysicalReciprocalJacobian :
    Continuous (crossoverRankOnePhysicalReciprocalJacobian (l:=l)) := by
  let V (i : J) (b : J → ℝ) := Real.exp (cyclicPrefixValues b i)
  let B (b : J → ℝ) := (∑ j, V j b)/((l+1:ℕ):ℝ)
  have hV (i : J) : Continuous (V i) := by
    simp only [V,cyclicPrefixValues_eq_sum_prefixBonds]
    fun_prop
  have hB : Continuous B := by
    unfold B
    fun_prop
  have hB₀ (b : J → ℝ) : B b≠0 := by
    have hSum : 0 < ∑ j, V j b :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨0,Finset.mem_univ _⟩
    unfold B
    positivity
  have hInv (i : J) : Continuous (fun b : J → ℝ ↦ (crossoverRankOnePhysicalMass b i)⁻¹) :=
    ((hV i).div hB hB₀).inv₀ (fun b ↦ (crossoverRankOnePhysicalMass_pos b i).ne')
  unfold crossoverRankOnePhysicalReciprocalJacobian
  fun_prop

set_option maxHeartbeats 1800000 in
theorem exists_integral_pow_crossoverRankOnePhysicalReciprocalJacobian_le
    {δ A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0<A) (p : ℕ) :
    ∃ K>0, ∀ {l : ℕ}, 2≤l+1 → ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ((l+1:ℕ):ℝ)/W≤A →
      let ν := Measure.pi (fun _ : Fin (l+1) ↦ gaussianReal 0 1)
      let R (x : Fin (l+1) → ℝ) :=
        crossoverRankOnePhysicalReciprocalJacobian (crossoverRankOneScalarReference q W x)^p
      Integrable R ν ∧ (∫ x, R x ∂ν)≤K := by
  let d := 2*((p:ℝ)+1)*Real.sqrt A
  have hd : 0<d := by unfold d; positivity
  obtain ⟨K,hK,HK⟩ := exists_integral_exp_mul_norm_quadraticRingInterpolatedPathLaw_le hδ hδ₁ hd
  refine ⟨K,hK,?_⟩
  intro l hL q W hq hBulk hW hAsp ν Jₚ
  let κ := crossoverScalarARScale q
  let r := crossoverScalarARParameter q
  let X := ringCyclicGaussianPathSample κ r l
  have hX : Continuous X := continuous_ringCyclicGaussianPathSample κ r l
  let G (f : C(unitInterval,ℝ)) := Real.exp (d*‖f‖)
  have hG : Continuous G := by unfold G; fun_prop
  obtain ⟨hκ,hr,hdg,hbg⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hBulk
  have hLaw : (quadraticRingInterpolatedPathLaw q W (l+1) : Measure C(unitInterval,ℝ)) = ν.map X :=
    quadraticRingInterpolatedPathLaw_eq_cyclicGaussianSample (lt_of_lt_of_le (by norm_num) hκ)
      (hr.trans_lt (by linarith only [hδ])) (by linarith only [hdg]) (by linarith only [hbg]) hW l
  obtain ⟨hI,hK'⟩ := HK hq hBulk hW (Nat.succ_pos l)
  rw [hLaw] at hI hK'
  have hGX : Integrable (G ∘ X) ν := (integrable_map_measure hG.aestronglyMeasurable hX.measurable.aemeasurable).mp hI
  have hDom (x : Fin (l+1) → ℝ) : ‖Jₚ x‖≤G (X x) := by
    let b := crossoverRankOneScalarReference q W x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (crossoverRankOnePhysicalReciprocalJacobian_nonneg b) _)]
    have h := crossoverRankOnePhysicalReciprocalJacobian_le_exp ⟨b,sum_crossoverRankOneScalarReference q W x⟩
    rw [ringIncrementPathReadout_crossoverRankOneScalarReference hq hδ hδ₁ hBulk hW hL,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    change crossoverRankOnePhysicalReciprocalJacobian b^p≤Real.exp (d*‖X x‖)
    refine (pow_le_pow_left₀ (crossoverRankOnePhysicalReciprocalJacobian_nonneg b) h p).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hD : (p:ℝ)*2*Real.sqrt (((l+1:ℕ):ℝ)/W)≤d := by
      unfold d
      calc
        _ ≤ (p:ℝ)*2*Real.sqrt A := by gcongr
        _ ≤ _ := by nlinarith only [Real.sqrt_nonneg A]
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  have hJ : Continuous Jₚ :=
    (continuous_crossoverRankOnePhysicalReciprocalJacobian.comp
      (continuous_crossoverRankOneScalarReference q W)).pow p
  have hJI : Integrable Jₚ ν :=
    hGX.mono' hJ.aestronglyMeasurable (ae_of_all _ hDom)
  refine ⟨hJI,(integral_mono hJI hGX fun x ↦ (le_abs_self _).trans (hDom x)).trans ?_⟩
  change (∫ x, G (X x) ∂ν)≤K
  rwa [← integral_map hX.measurable.aemeasurable hG.aestronglyMeasurable]

end NHBandPoisson
