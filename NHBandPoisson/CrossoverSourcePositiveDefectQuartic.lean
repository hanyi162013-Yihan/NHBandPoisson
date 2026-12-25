module

public import NHBandPoisson.CrossoverPositiveDefectGaussian
public import NHBandPoisson.GinibreGaussianClippedQuartic

/-! The clipped quartic source loss has a bounded exponential moment
under the defect-sector Gaussian, uniformly in the deleted set. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Kronecker

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "V[" k "," n "]" => EuclideanSpace ℝ (Fin n × K[k])

def crossoverSourcePositiveDefectClippedQuartic {k n : ℕ} (ε : ℝ) (x : V[k,n]) : ℝ :=
  ∑ p, min ((x p)^4) (ε^2*(x p)^2)

theorem continuous_crossoverSourcePositiveDefectClippedQuartic {k n : ℕ} (ε : ℝ) :
    Continuous (crossoverSourcePositiveDefectClippedQuartic (k := k) (n := n) ε) := by
  unfold crossoverSourcePositiveDefectClippedQuartic
  exact continuous_finsetSum _ fun p _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous).pow 4).min
    (((EuclideanSpace.proj (𝕜 := ℝ) p).continuous.pow 2).const_mul _)

set_option maxHeartbeats 6500000 in
theorem exists_integral_exp_crossoverSourcePositiveDefectQuartic_le (k : ℕ) {δ c B : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hc : 0<c) (hc' : c≤1) (hB : 0≤B) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ} {q W ε t : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ → 0≤t → t≤B →
      ∀ (D : Finset (Fin n)),
      let A := crossoverPositiveDefectPrecision k q c D
      let μ := multivariateGaussian (0:V[k,n]) ((2*W)⁻¹ • A⁻¹)
      let F := crossoverSourcePositiveDefectClippedQuartic ε
      Integrable (fun x ↦ Real.exp (t*W*F x)) μ ∧
        (∫ x,Real.exp (t*W*F x) ∂μ) ≤ Real.exp (C*t*(n:ℝ)/W) := by
  let a := min (δ/9) c
  have ha : 0<a := lt_min (by positivity) hc
  let r := a/(8*(1+B))
  have hr : 0<r := by unfold r; positivity
  let d := (Fintype.card K[k]:ℝ)
  have hd : 0<d := by
    unfold d
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Sum.inl (0:Fin (k+1))⟩ : 0<Fintype.card K[k])
  obtain ⟨L,hL,hQuartic⟩ := exists_integral_exp_ginibreClippedQuartic_le_uniform
  refine ⟨Real.sqrt r,L*d/a^2,Real.sqrt_pos.mpr hr,by positivity,?_⟩
  intro n q W ε t hq hBulk hW hε hCut ht htB D A μ F
  let P := crossoverDefectPrecision q c D
  let S : Matrix (Fin n) (Fin n) ℝ := (2*W)⁻¹ • P⁻¹
  let T := S ⊗ₖ (1:Matrix K[k] K[k] ℝ)
  let v : ℝ≥0 := ⟨(a*W)⁻¹,by positivity⟩
  have hv : 0<v := inv_pos.mpr (mul_pos ha hW)
  obtain ⟨hS,hCov⟩ := crossoverDefectPrecision_shifted_covariance_bounds
    hq hδ hδ' hBulk hc hc' hW (d := 0) (by positivity : 0≤min (δ/9) c/2) D
  simp only [zero_smul,sub_zero] at hS hCov
  have hT : T.PosSemidef := hS.posSemidef.kronecker Matrix.PosSemidef.one
  have hDom : ((v:ℝ) • (1:Matrix (Fin n × K[k]) (Fin n × K[k]) ℝ)-T).PosSemidef := by
    have h := hCov.kronecker (Matrix.PosSemidef.one : (1:Matrix K[k] K[k] ℝ).PosSemidef)
    refine (show ((v:ℝ) • (1:Matrix (Fin n × K[k]) (Fin n × K[k]) ℝ)-T) =
      (((v:ℝ) • (1:Matrix (Fin n) (Fin n) ℝ)-S) ⊗ₖ (1:Matrix K[k] K[k] ℝ)) from ?_) ▸ h
    rw [← Matrix.one_kronecker_one,← Matrix.smul_kronecker]
    ext i j
    simp only [T,Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]
  have hTA : (2*W)⁻¹ • A⁻¹=T := by
    change (2*W)⁻¹ • (P ⊗ₖ (1:Matrix K[k] K[k] ℝ))⁻¹ = T
    rw [Matrix.inv_kronecker,inv_one,← Matrix.smul_kronecker]
  have hCut₂ : ε^2≤r := (pow_le_pow_left₀ hε.le hCut 2).trans_eq (Real.sq_sqrt hr.le)
  have hSmall : 2*(t*W)*ε^2≤(4*(v:ℝ))⁻¹ := by
    change 2*(t*W)*ε^2≤(4*(a*W)⁻¹)⁻¹
    rw [show (4*(a*W)⁻¹)⁻¹=(a*W)/4 by field_simp]
    refine (mul_le_mul_of_nonneg_left hCut₂ (by positivity)).trans ?_
    unfold r
    have h : 0<8*(1+B) := by positivity
    rw [← mul_div_assoc,div_le_iff₀ h]
    nlinarith only [mul_le_mul_of_nonneg_left htB (show 0≤a*W by positivity),
      show 0≤a*W from by positivity]
  have h := hQuartic hv hT hDom ε (mul_nonneg ht hW.le) hSmall
  change Integrable (fun x ↦ Real.exp (t*W*F x))
    (multivariateGaussian (0:V[k,n]) T) ∧ _ at h
  change Integrable (fun x ↦ Real.exp (t*W*F x)) (multivariateGaussian (0:V[k,n]) ((2*W)⁻¹ • A⁻¹)) ∧
    (∫ x, Real.exp (t*W*F x) ∂(multivariateGaussian (0:V[k,n]) ((2*W)⁻¹ • A⁻¹))) ≤ _
  rw [hTA]
  refine ⟨h.1,h.2.trans_eq ?_⟩
  congr 1
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  change L*((a*W)⁻¹)^2*(t*W)*((n:ℝ)*d)=_
  field_simp

end NHBandPoisson
