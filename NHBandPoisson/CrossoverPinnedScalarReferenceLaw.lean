module

public import NHBandPoisson.CrossoverRankOneReferenceProfile
public import NHBandPoisson.CrossoverGaussianIndependentBlocks
public import NHBandPoisson.GinibreScalarTangentFreeLaw

/-! The finite pinned innovations generate exactly the quadratic
reference, including its density in the free coordinates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped ENNReal BigOperators Matrix

namespace NHBandPoisson

set_option maxHeartbeats 1900000 in
theorem map_crossoverPinnedScalarReference_eq_quadraticRingGaussianIncrementLaw
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    {l : ℕ} (hL : 2≤l+1) :
    let T (x : Fin (l+1) → ℝ) : RingIncrements (l+1) :=
      ⟨crossoverRankOneScalarReference q W x,sum_crossoverRankOneScalarReference q W x⟩
    (crossoverGaussianBlockLaw (l+1)).map T =
      (quadraticRingGaussianIncrementLaw q W l : Measure (RingIncrements (l+1))) := by
  intro T
  let ℓ := l+1
  let V := EuclideanSpace ℝ (Fin ℓ)
  let κ := crossoverScalarARScale q
  let ρ := crossoverScalarARParameter q
  let A := cyclicGaussianInnovationMatrix κ ρ W ℓ
  let B := cyclicGaussianInnovationMatrix κ ρ 1 ℓ
  let L := rectangularEuclideanLinear A
  let R := Prod.fst ∘ (addRingMeanEquiv l).symm
  let U : (Fin ℓ → ℝ) → V := WithLp.toLp 2
  let ν := crossoverGaussianBlockLaw ℓ
  obtain ⟨hκ,hρ,hd,hb⟩ := crossoverScalarAR_coefficients hq hδ hδ₁ hBulk
  have hκ₀ : 0<κ := (by norm_num : (0:ℝ)<1/9).trans_le hκ
  have hρ₁ : |ρ|<1 := hρ.trans_lt (by linarith only [hδ])
  have hCov : A*Aᴴ=W⁻¹ • (flatScorePrecision q ℓ)⁻¹ :=
    cyclicGaussianInnovationMatrix_covariance hκ₀ hW hρ₁ (by linarith only [hd]) (by linarith only [hb]) _
  have hR : Measurable R := measurable_fst.comp (addRingMeanEquiv l).symm.continuous.measurable
  have hL' : Measurable L := L.continuous.measurable
  have hU : Measurable U := (PiLp.continuous_toLp 2 _).measurable
  have hB : A=(Real.sqrt W)⁻¹ • B := by
    unfold A B cyclicGaussianInnovationMatrix
    rw [one_mul,Real.sqrt_mul hW.le,mul_inv,smul_smul]
  have hT : T=R ∘ L ∘ U := by
    funext x
    apply Subtype.ext
    funext i
    change crossoverRankOneScalarReference q W x i=((addRingMeanEquiv l).symm (L (U x))).1.val i
    rw [addRingMeanEquiv_symm_fst]
    let e := (finRotate ℓ).symm
    let w := crossoverScalarARWeight q ℓ
    let f := crossoverFilteredInnovation e (Finset.range ℓ) w x
    have hVal (i : Fin ℓ) : L (U x) i = (Real.sqrt W)⁻¹*f i := by
      change (A *ᵥ x) i=_
      rw [hB,Matrix.smul_mulVec,crossoverScalarAR_innovation_mulVec_eq_filtered hq hδ hδ₁ hBulk hL]
      rfl
    unfold crossoverRankOneScalarReference crossoverRankOneReferenceIncrement
    rw [ite_eq_left (show true=true from rfl),crossoverFilteredInnovation_pinned_eq]
    change (f i-(∑ j, f j)/(ℓ:ℝ))/Real.sqrt W = quadraticRingCenteredIncrement (L (U x)) i
    simp only [quadraticRingCenteredIncrement,hVal,← Finset.mul_sum]
    ring
  change ν.map T=(quadraticRingReferenceGaussian q W ℓ).map R
  rw [hT,← Measure.map_map hR (hL'.comp hU),← Measure.map_map hL' hU,
    show ν.map U=stdGaussian V from map_pi_eq_stdGaussian,
    show (stdGaussian V).map L=multivariateGaussian 0 (A*Aᴴ) from map_stdGaussian_rectangularEuclideanLinear A,
    hCov]
  rfl

theorem map_crossoverPinnedScalarReference_free_eq_freeIncrementLaw
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    {l : ℕ} (hL : 2≤l+1) :
    (crossoverGaussianBlockLaw (l+1)).map
      (fun x (i : Fin l) ↦ crossoverRankOneScalarReference q W x i.castSucc) =
      (quadraticRingGaussianIncrementLaw q W l : Measure (RingIncrements (l+1))).map
        ringFreeIncrements := by
  let T (x : Fin (l+1) → ℝ) : RingIncrements (l+1) :=
    ⟨crossoverRankOneScalarReference q W x,sum_crossoverRankOneScalarReference q W x⟩
  have hT : Measurable T := ((continuous_crossoverRankOneScalarReference _ _).subtype_mk
    (sum_crossoverRankOneScalarReference _ _)).measurable
  change (crossoverGaussianBlockLaw (l+1)).map (ringFreeIncrements ∘ T)=_
  rw [← Measure.map_map continuous_ringFreeIncrements.measurable hT,
    map_crossoverPinnedScalarReference_eq_quadraticRingGaussianIncrementLaw hq hδ hδ₁ hBulk hW hL]

theorem map_crossoverPinnedScalarReference_free_eq_density
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    {l : ℕ} (hL : 2≤l+1) :
    let Z := ginibreScalarTangentPartition l q W
    Z≠0 ∧ Z≠⊤ ∧
      (crossoverGaussianBlockLaw (l+1)).map (fun x i ↦ crossoverRankOneScalarReference q W x i.castSucc) =
        Z⁻¹ • volume.withDensity (ginibreScalarTangentFreeWeight q W) := by
  intro Z
  obtain ⟨h₀,hTop,h⟩ := ginibreScalarTangentFreeLaw_density hq hδ hδ₁ hBulk hW l
  exact ⟨h₀,hTop,(map_crossoverPinnedScalarReference_free_eq_freeIncrementLaw
    hq hδ hδ₁ hBulk hW hL).trans h⟩

end NHBandPoisson
