module

public import NHBandPoisson.CrossoverRankOneHaarBlockLaw
public import NHBandPoisson.RingAmplitudeShares

/-! The scalar Gaussian constraint and the pinned Gamma density
give the periodic positive action at a rank-one source. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1 ⊕ Fin m
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

def crossoverRankOneAverageMass (s : J → ℝ) (i : J) : ℝ :=
  (s ((finRotate (l+1)).symm i)+s i+s (finRotate (l+1) i))/3

theorem crossoverRankOneAverageMass_pos {s : J → ℝ} (hs : ∀ i, 0<s i) (i : J) :
    0<crossoverRankOneAverageMass s i := by
  unfold crossoverRankOneAverageMass
  exact div_pos (add_pos (add_pos (hs _) (hs _)) (hs _)) (by norm_num)

def crossoverRankOneConstraintDensity (k : ℕ) (a : ℂ) (s : J → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((k+1:ℝ)/Real.pi)^((k+1)*(l+1)) *
    Real.exp (-(k+1:ℝ)*‖a‖^2*(∑ i,s i/crossoverRankOneAverageMass s i)) /
      ∏ i, crossoverRankOneAverageMass s i^(k+1))

theorem measurable_crossoverRankOneConstraintDensity (k l : ℕ) (a : ℂ) :
    Measurable (crossoverRankOneConstraintDensity (l:=l) k a) := by
  unfold crossoverRankOneConstraintDensity crossoverRankOneAverageMass
  fun_prop

private theorem rankOneScalarMatrix_mul (a b : ℂ) :
    crossoverRankOneScalarMatrix a * crossoverRankOneScalarMatrix b =
      crossoverRankOneScalarMatrix (a*b) := by
  simp [crossoverRankOneScalarMatrix,smul_smul,mul_comm]

private theorem rankOneScalarMatrix_inv (a : ℂ) (ha : a ≠ 0) :
    (crossoverRankOneScalarMatrix a)⁻¹=crossoverRankOneScalarMatrix a⁻¹ := by
  let u := Units.mk0 a ha
  change (u • (1:M))⁻¹=u⁻¹ • (1:M)
  rw [Matrix.inv_smul' _ _ (by simp)]
  simp

set_option maxHeartbeats 1200000 in
theorem schurFlagRowConstraintDensity_rankOne_eq (hL : 3≤l+1)
    (d : R ≃ Site (1+k) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (u : ComplexUnitary R)
    (hMass : ∀ i, (schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef)
    (hV : ∀ r, (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding
      (schurFlagReindexedRingSupport d) q) (schurFlagUnitaryColumns u) r).det ≠ 0)
    (a : ℂ) :
    schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) q
      (6*(((1+k:ℕ):ℝ≥0)))⁻¹ (schurFlagUnitaryColumns u) (crossoverRankOneScalarMatrix a) =
      crossoverRankOneConstraintDensity k a (crossoverRankOneSchurBlockMass d u) := by
  let V := schurFlagUnitaryColumns u
  let s := crossoverRankOneSchurBlockMass d u
  let c := crossoverRankOneAverageMass s
  have hs (i : J) : 0<s i := crossoverRankOneSchurBlockMass_pos d u hMass i
  have hc (i : J) : 0<c i := crossoverRankOneAverageMass_pos hs i
  have hB (i : J) : schurFlagRingBlockMass d V i = crossoverRankOneScalarMatrix (s i) := by
    have h := (hMass i).det_pos
    rw [Matrix.det_fin_one] at h
    ext p r
    have hp : p=0 := Subsingleton.elim _ _
    have hr : r=0 := Subsingleton.elim _ _
    subst p r
    simp only [crossoverRankOneScalarMatrix,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    exact Complex.ext rfl (by simpa only [eq_comm,Complex.ofReal_im] using (Complex.pos_iff.mp h).2)
  have hC (i : J) : schurFlagRingBlockCovariance d V i = crossoverRankOneScalarMatrix (c i) := by
    rw [schurFlagRingBlockCovariance_eq_threePointAverage hL]
    unfold frameMassThreePointAverage
    rw [hB,hB,hB]
    ext p r
    have hp : p=0 := Subsingleton.elim _ _
    have hr : r=0 := Subsingleton.elim _ _
    subst p r
    simp [c,crossoverRankOneAverageMass,crossoverRankOneScalarMatrix,
      div_eq_inv_mul]
  have hD (i : J) : (schurFlagRingBlockCovariance d V i).det.re=c i := by
    simp [hC,crossoverRankOneScalarMatrix]
  have hA : (crossoverRankOneScalarMatrix a)ᴴ=crossoverRankOneScalarMatrix (conj a) := by
    simp [crossoverRankOneScalarMatrix,Matrix.conjTranspose_smul]
  have hTrace (i : J) :
      ((crossoverRankOneScalarMatrix a)ᴴ * schurFlagRingBlockMass d V i *
        crossoverRankOneScalarMatrix a * (schurFlagRingBlockCovariance d V i)⁻¹).trace.re =
      ‖a‖^2*(s i/c i) := by
    have hn : (c i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i).ne'
    rw [hA,hB,hC,rankOneScalarMatrix_inv _ hn]
    simp only [rankOneScalarMatrix_mul]
    simp only [crossoverRankOneScalarMatrix,Matrix.trace_smul,Matrix.trace_one,
      Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one]
    rw [mul_right_comm (conj a) (s i:ℂ),mul_comm (conj a) a,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  rw [schurFlagRowConstraintDensity_eq_ringBlockTrace d q (by omega) V _ hV]
  unfold schurFlagRingSchurCost crossoverRankOneConstraintDensity
  simp_rw [hD,hTrace,← Finset.mul_sum]
  have hw : ((1+k:ℕ):ℝ)=(k+1:ℝ) := by push_cast; ring
  have hwN : 1+k=k+1 := Nat.add_comm _ _
  rw [hw,hwN,one_mul,mul_comm (l+1) (k+1)]
  change ENNReal.ofReal (_*Real.exp (-(k+1:ℝ)*(‖a‖^2*(∑ i,s i/c i)))/_) =
    ENNReal.ofReal (_*Real.exp (-(k+1:ℝ)*‖a‖^2*(∑ i,s i/c i))/_)
  rw [mul_assoc (-(k+1:ℝ))]

private theorem pinnedProfileAverageMass_eq (x : Fin l → ℝ) (i : J) :
    let b := (pinnedIncrementEquiv l x).val
    crossoverRankOneAverageMass (normalizeCoordinateWeights (pinnedProfileMass x)) i =
      normalizeCoordinateWeights (pinnedProfileMass x) i *
        (neighborhoodRatio (b ((finRotate (l+1)).symm i)) (b i)/3) := by
  intro b
  let μ := pinnedProfileMass x
  have h₀ : μ ((finRotate (l+1)).symm i) = μ i*Real.exp (-b ((finRotate (l+1)).symm i)) := by
    simpa only [cycleNeighbor,shareNumerator,ite_true] using pinnedProfileMass_eq_neighbor_numerator x i 0
  have h₂ : μ (finRotate (l+1) i) = μ i*Real.exp (b i) := by
    have ha : (2:Fin 3) ≠ 0 := by decide
    have hb : (2:Fin 3) ≠ 1 := by decide
    simpa only [cycleNeighbor,shareNumerator,ha,hb,ite_false] using
      pinnedProfileMass_eq_neighbor_numerator x i 2
  unfold crossoverRankOneAverageMass normalizeCoordinateWeights neighborhoodRatio
  dsimp only [μ] at h₀ h₂
  rw [h₀,h₂]
  ring

/-- The pinned simplex Jacobian cancels the reciprocal radial mass factors.
The remaining dependence on the pinned profile is the periodic positive action. -/
theorem pinnedGammaProfileDensity_mul_crossoverRankOneConstraintDensity
    (k : ℕ) (a : ℂ) (x : Fin l → ℝ) :
    let N := (k+1)*(l+1)
    pinnedGammaProfileDensity k l x *
        crossoverRankOneConstraintDensity k a (normalizeCoordinateWeights (pinnedProfileMass x)) =
      (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(l+1) * ((((N-1).factorial : ℕ) : ℝ≥0∞)) *
        ENNReal.ofReal (((k+1:ℝ)/Real.pi)^N * Real.exp (-(N:ℝ)*‖a‖^2)) *
        ENNReal.ofReal (Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) (pinnedIncrementEquiv l x).val)) := by
  intro N
  let μ := pinnedProfileMass x
  let s := normalizeCoordinateWeights μ
  let b := (pinnedIncrementEquiv l x).val
  let A (i : J) := neighborhoodRatio (b ((finRotate (l+1)).symm i)) (b i)/3
  have hμ (i : J) : 0<μ i := by rw [show μ i = _ from pinnedProfileMass_eq_exp x i]; positivity
  have hS : 0<∑ i, μ i := Finset.sum_pos (fun i _ ↦ hμ i) Finset.univ_nonempty
  have hs (i : J) : 0<s i := div_pos (hμ i) hS
  have hA (i : J) : 0<A i := div_pos (neighborhoodRatio_pos _ _) (by norm_num)
  have hC (i : J) : crossoverRankOneAverageMass s i=s i*A i := pinnedProfileAverageMass_eq x i
  have hProd : (∏ i, s i^(k+1)) =
      Real.exp (((k+1:ℕ):ℝ)*∑ j,x j)*(∑ i, μ i)⁻¹^N := by
    simp only [s,normalizeCoordinateWeights,div_eq_mul_inv,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
    have hμProd : (∏ i, μ i) = Real.exp (∑ j,x j) := by
      rw [Fin.prod_univ_succ]
      change 1*(∏ j, Real.exp (x j))=_
      rw [one_mul,Real.exp_sum]
    rw [Finset.prod_pow,hμProd,← Real.exp_nat_mul]
  have hRatio (i : J) : s i/crossoverRankOneAverageMass s i=3/
      neighborhoodRatio (b ((finRotate (l+1)).symm i)) (b i) := by
    rw [hC,div_mul_eq_div_div,div_self (hs i).ne',one_div]
    unfold A
    rw [inv_div]
  have hEnergy : periodicEnergy (‖a‖^2) b =
      (∑ i, Real.log (A i)) + ‖a‖^2*((∑ i, s i/crossoverRankOneAverageMass s i)-(l+1:ℝ)) := by
    unfold periodicEnergy localEnergy ratioEnergy
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← hRatio,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,A,Nat.cast_succ]
  have hExp : Real.exp (-((k+1:ℝ)*(l+1:ℝ))*‖a‖^2) *
      Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b) =
      Real.exp (-(k+1:ℝ)*‖a‖^2*(∑ i,s i/crossoverRankOneAverageMass s i)) *
        Real.exp (∑ i,-(k+1:ℝ)*Real.log (A i)) := by
    rw [← Real.exp_add,← Real.exp_add,hEnergy,← Finset.mul_sum]
    congr 1
    ring
  have hExpProd : Real.exp (∑ i,-(k+1:ℝ)*Real.log (A i))=(∏ i, A i^(k+1))⁻¹ := by
    rw [Real.exp_sum,← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [neg_mul,Real.exp_neg]
    congr 1
    have hCast : (k+1:ℝ)=((k+1:ℕ):ℝ) := by norm_num
    rw [hCast,Real.exp_nat_mul,Real.exp_log (hA i)]
  have hCancel : (∏ i,s i^(k+1)) /
      (∏ i,crossoverRankOneAverageMass s i^(k+1))=(∏ i,A i^(k+1))⁻¹ := by
    simp_rw [hC,mul_pow]
    rw [Finset.prod_mul_distrib,div_mul_eq_div_div,div_self]
    · rw [one_div]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hs i).ne'
  unfold pinnedGammaProfileDensity crossoverRankOneConstraintDensity
  dsimp only
  rw [← hProd,mul_assoc,← ENNReal.ofReal_mul
    (Finset.prod_nonneg (fun i _ ↦ (pow_pos (hs i) _).le))]
  let C : ℝ≥0∞ := (((k.factorial : ℕ) : ℝ≥0∞)⁻¹)^(l+1) * ((((N-1).factorial : ℕ) : ℝ≥0∞))
  change C * ENNReal.ofReal _ = C * ENNReal.ofReal _ * ENNReal.ofReal _
  rw [mul_assoc C]
  apply congrArg (C * ·)
  rw [← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal ((∏ i, s i^(k+1)) *
    (((k+1:ℝ)/Real.pi)^N * Real.exp (-(k+1:ℝ)*‖a‖^2*(∑ i,s i/crossoverRankOneAverageMass s i)) /
      ∏ i, crossoverRankOneAverageMass s i^(k+1))) =
    ENNReal.ofReal ((((k+1:ℝ)/Real.pi)^N * Real.exp (-(N:ℝ)*‖a‖^2)) *
      Real.exp (-(k+1:ℝ)*periodicEnergy (‖a‖^2) b))
  congr 1
  rw [mul_div_left_comm,hCancel]
  have hN : (N:ℝ)=(k+1:ℝ)*(l+1:ℝ) := by unfold N; push_cast; rfl
  rw [hN,mul_assoc (((k+1:ℝ)/Real.pi)^N),← hExpProd,← hExp,← mul_assoc]

end NHBandPoisson
