module

public import NHBandPoisson.CrossoverCenterAngularEdge
public import NHBandPoisson.CrossoverFlatQuadraticTrace
public import NHBandPoisson.CrossoverEdgeFrobeniusContraction

/-! Exact finite-ring trace contractions for the center angular edge
perturbation. Only the trace of a pair of angular increments remains. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F × F) (F × F) ℂ

def crossoverCenterAngularEdgeLag (h : J) : ℂ :=
  (2/9)^2*crossoverFlatBlockQuadraticLagCoefficient 0 false false false false 0 0 h +
  (2/9)*(1/9)*crossoverFlatBlockQuadraticLagCoefficient 0 false false false false 0 1 h +
  (1/9)*(2/9)*crossoverFlatBlockQuadraticLagCoefficient 0 false false false false 1 0 h +
  (1/9)^2*crossoverFlatBlockQuadraticLagCoefficient 0 false false false false 1 1 h

theorem trace_ginibreCenterInverse_mul_angularEdge (Z : J → M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    (K⁻¹*crossoverCenterAngularEdgePerturbation Z).trace =
      (k:ℂ)*((2/9)*G⁻¹ (.inr 0) (.inr 0)+(1/9)*G⁻¹ (.inr 1) (.inr 0))*
        (∑ i, (Z i).trace) := by
  intro G K
  have hG : IsUnit G.det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  unfold crossoverCenterAngularEdgePerturbation
  rw [Matrix.mul_add, Matrix.trace_add, trace_ginibreFlatShiftedBlockPerturbation 0 hG,
    trace_ginibreFlatShiftedBlockPerturbation 0 hG]
  simp only [ginibreSiteEdgeLabel, Bool.false_eq_true, ite_false, Matrix.trace_smul,
    Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem trace_ginibreCenterInverse_mul_angularEdge_pair (Z T : J → M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    ((K⁻¹*crossoverCenterAngularEdgePerturbation Z)*
      (K⁻¹*crossoverCenterAngularEdgePerturbation T)).trace =
      (k:ℂ)*∑ h : J, crossoverCenterAngularEdgeLag h*∑ i : J,(Z i*T (i+h)).trace := by
  intro G K
  have hG : IsUnit G.det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
  let Q (b : ℂ) (Z : J → M) (i : J) : P := b • ((1:M) ⊗ₖ Z i)
  have hPair (d e : J) (b c : ℂ) :
      ((K⁻¹*ginibreShiftedBlockPerturbation false false d (Q b Z))*
        (K⁻¹*ginibreShiftedBlockPerturbation false false e (Q c T))).trace =
        (b*c*(k:ℂ))*∑ h : J, crossoverFlatBlockQuadraticLagCoefficient 0 false false false false d e h*
          ∑ i : J,(Z i*T (i+h)).trace := by
    rw [trace_ginibreFlatInverse_shiftedBlock_pair 0 hG]
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    simp_rw [← mul_assoc, ← Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  change ((K⁻¹*(ginibreShiftedBlockPerturbation false false 0 (Q (2/9) Z) +
      ginibreShiftedBlockPerturbation false false 1 (Q (1/9) Z)))*
    (K⁻¹*(ginibreShiftedBlockPerturbation false false 0 (Q (2/9) T) +
      ginibreShiftedBlockPerturbation false false 1 (Q (1/9) T)))).trace = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hPair,
    crossoverCenterAngularEdgeLag, pow_two]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The quadratic logarithm of the actual center angular jet has
one local second-variation term and one summable lag contraction. -/
theorem crossoverEdgeTraceLogCoefficient_center_angular (Y : J → M) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) 0
    let K := G ⊗ₖ (1:P)
    crossoverEdgeTraceLogCoefficient K
      (crossoverCenterAngularEdgePerturbation (fun i ↦ (-Complex.I) • Y i))
      (crossoverCenterAngularEdgePerturbation (fun i ↦ (-(1/2):ℂ) • Y i^2)) =
        ((k:ℂ)/2) *
          ((∑ h : J, crossoverCenterAngularEdgeLag h * ∑ i : J, (Y i * Y (i+h)).trace) -
            ((2/9)*G⁻¹ (.inr 0) (.inr 0)+(1/9)*G⁻¹ (.inr 1) (.inr 0)) *
              (∑ i, (Y i^2).trace)) := by
  intro G K
  rw [crossoverEdgeTraceLogCoefficient, pow_two,
    trace_ginibreCenterInverse_mul_angularEdge,
    trace_ginibreCenterInverse_mul_angularEdge_pair]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  have hPhase (a : ℂ) : -Complex.I * (-Complex.I*a) = -a := by
    rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
  simp only [hPhase, Finset.sum_neg_distrib, mul_neg]
  ring

end NHBandPoisson
