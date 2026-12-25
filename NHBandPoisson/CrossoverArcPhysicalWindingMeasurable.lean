module

public import NHBandPoisson.CrossoverArcPhysicalWindingIntegral
public import NHBandPoisson.CrossoverRankOneNormalFactorMeasurable
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Measurability of the actual signed companion integral in the
log-mass increments, including arbitrary spatial source profiles. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J⊕J
local notation "I" => S⊕(Unit⊕Unit)
local notation "M" => Matrix J J ℂ
local notation "Prev" => Equiv.symm (finRotate (l+1))

private theorem measurable_arcPhysicalMass (i : J) :
    Measurable (fun b : J→ℝ ↦ crossoverRankOnePhysicalMass b i) := by
  simp only [crossoverRankOnePhysicalMass,cyclicPrefixValues_eq_sum_prefixBonds]
  fun_prop

private theorem measurable_arcPhysicalPhase (i : J) :
    Measurable (fun y : J→ℝ ↦ crossoverRankOneAngularScalar y i) := by
  simp only [crossoverRankOneAngularScalar_eq_exp,cyclicPrefixValues_eq_sum_prefixBonds]
  fun_prop

set_option maxHeartbeats 1800000 in
private theorem measurable_arcActualSource (a s : J→ℂ) :
    Measurable (fun b : J→ℝ ↦ crossoverArcActualCanonicalSource b a s) := by
  let f (b : J→ℝ) (i : J) :=
    ginibreRingFrameNormalScale l*(Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ)
  have hf (i : J) : Measurable (fun b ↦ f b i) :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      (measurable_arcPhysicalMass i))).const_mul _
  have hS (b : J→ℝ) : crossoverArcActualCanonicalSource b a s =
      (Matrix.diagonal s+Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel (f b)))*
        crossoverArcAmplitudeStaircase (f b) := crossoverArcActualCanonicalSource_eq_site_mul b a s
  simp_rw [hS]
  have hK : Measurable (fun b ↦ crossoverArcAmplitudeMeanKernel (f b)) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases hij : Adjacent i j
    · simp only [crossoverArcAmplitudeMeanKernel,Matrix.of_apply,hij,ite_true]
      have hD : Measurable (fun b ↦ (crossoverArcAmplitudeNeighborMass (f b) i:ℂ)) := by
        apply Complex.continuous_ofReal.measurable.comp
        unfold crossoverArcAmplitudeNeighborMass
        apply Finset.measurable_fun_sum
        intro j _
        split_ifs <;> first | exact (hf j).norm.pow_const 2 | exact measurable_const
      exact ((hf i).mul ((Complex.continuous_conj.measurable).comp (hf j))).div hD
    · simpa only [crossoverArcAmplitudeMeanKernel,Matrix.of_apply,hij,ite_false] using measurable_const
  have hT : Measurable (fun b ↦ crossoverArcAmplitudeStaircase (f b)) := by
    apply Measurable.of_eval_matrix
    intro i j
    by_cases hij : j < i
    · simpa only [crossoverArcAmplitudeStaircase,Matrix.of_apply,hij,ite_true] using (show Measurable (fun b ↦ f b i/f b j) from (hf i).div (hf j))
    · simpa only [crossoverArcAmplitudeStaircase,Matrix.of_apply,hij,ite_false] using measurable_const
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun b ↦ ∑ k : J,
    (Matrix.diagonal s+Matrix.diagonal a*(1-crossoverArcAmplitudeMeanKernel (f b))) i k *
      crossoverArcAmplitudeStaircase (f b) k j)
  apply Finset.measurable_fun_sum
  intro k _
  simp only [Matrix.add_apply,Matrix.diagonal_mul,Matrix.sub_apply]
  exact (measurable_const.add ((measurable_const.sub (hK.eval_matrix (i:=i) (j:=k))).const_mul _)).mul
    (hT.eval_matrix (i:=k) (j:=j))

private theorem measurable_arcPairedColumns {Ω : Type*} [MeasurableSpace Ω]
    (p q : Ω→J→ℂ) (hp : ∀ i,Measurable (fun x ↦ p x i)) (hq : ∀ i,Measurable (fun x ↦ q x i)) :
    Measurable (fun x ↦ crossoverPairedNormalColumns (p x) (q x)) := by
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · exact hp i
  · exact measurable_const
  · exact measurable_const
  · exact hq i

set_option maxHeartbeats 5200000 in
theorem measurable_crossoverArcCenteredCompanionMatrix {Ω : Type*} [MeasurableSpace Ω]
    (hL : 3≤l+1) (a g : J→ℂ) (w : ℂ) {b y : Ω→J→ℝ} {R : Ω→J→ℂ}
    (hb : Measurable b) (hy : Measurable y) (hR : Measurable R) :
    Measurable (fun x ↦ crossoverArcCenteredCompanionMatrix (b x) (y x) a g w (R x)) := by
  let F (x : Ω) := crossoverRankOnePhysicalMass (b x)
  let u (x : Ω) := crossoverRankOneAngularScalar (y x)
  let v (x : Ω) (i : J) : ℂ := crossoverRankOnePositiveNormal (F x) i
  let z (x : Ω) (i : J) : ℂ := crossoverRankOneReciprocalNormal (F x) i
  have hF (i : J) : Measurable (fun x ↦ F x i) := (measurable_arcPhysicalMass i).comp hb
  have hu (i : J) : Measurable (fun x ↦ u x i) := (measurable_arcPhysicalPhase i).comp hy
  have hv (i : J) : Measurable (fun x ↦ v x i) := by
    unfold v crossoverRankOnePositiveNormal
    exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((hF i).div_const _))
  have hz (i : J) : Measurable (fun x ↦ z x i) := by
    unfold z crossoverRankOneReciprocalNormal
    exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      ((hF i).inv.div (Finset.measurable_fun_sum _ fun j _ ↦ (hF j).inv)))
  let P (x : Ω) := crossoverPairedNormalColumns (fun i ↦ g i*v x i) (fun i ↦ u x i*z x i)
  let Q (x : Ω) := crossoverPairedNormalColumns (fun i ↦ u x i*(g i*v x i)) (z x)
  have hP : Measurable P := measurable_arcPairedColumns _ _ (fun i ↦ (hv i).const_mul _) (fun i ↦ (hu i).mul (hz i))
  have hQ : Measurable Q := measurable_arcPairedColumns _ _ (fun i ↦ (hu i).mul ((hv i).const_mul _)) hz
  let D (x : Ω) := crossoverRankOneRegularSiteEdge (b x) (y x) (R x) 0
  have hD : Measurable D := measurable_crossoverRankOneRegularSiteEdge hL 0 hb hy hR
  let Z (x : Ω) := crossoverArcActualCanonicalSource (b x) a (fun i ↦ w*g i)
  have hZ : Measurable Z := (measurable_arcActualSource a (fun i ↦ w*g i)).comp hb
  let L (x : Ω) : S→ℂ := Sum.elim (fun _ ↦ 1) (u x)
  let V (x : Ω) : S→ℂ := Sum.elim (star ∘ u x) (fun _ ↦ 1)
  have hL' : Measurable L := by
    apply measurable_pi_iff.mpr
    rintro (i|i)
    · exact measurable_const
    · exact hu i
  have hV : Measurable V := by
    apply measurable_pi_iff.mpr
    rintro (i|i)
    · exact continuous_star.measurable.comp (hu i)
    · exact measurable_const
  have hC : Continuous (fun Z₀ : M ↦ ginibreResidualOffDiagonal Z₀) := by
    unfold ginibreResidualOffDiagonal
    fun_prop
  have hS : Measurable (fun x ↦ ginibreResidualOffDiagonal (Z x)) := hC.measurable.comp hZ
  change Measurable (fun x ↦ Matrix.fromBlocks
    (D x+Matrix.diagonal (L x)*ginibreResidualOffDiagonal (Z x)*Matrix.diagonal (V x)) (P x) (Q x)ᴴ
    (0 : Matrix (Unit⊕Unit) (Unit⊕Unit) ℂ))
  apply Measurable.of_eval_matrix
  rintro (i|i) (j|j)
  · simp only [Matrix.fromBlocks_apply₁₁,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact hD.eval_matrix.add ((((measurable_pi_apply i).comp hL').mul
      hS.eval_matrix).mul ((measurable_pi_apply j).comp hV)) 
  · exact hP.eval_matrix
  · simp only [Matrix.fromBlocks_apply₂₁,Matrix.conjTranspose_apply]
    exact continuous_star.measurable.comp hQ.eval_matrix
  · exact measurable_const

set_option maxHeartbeats 3400000 in
theorem measurable_crossoverArcPhysicalSignedWindingMoment
    (hL : 3≤l+1) (k : ℕ) (a g : J→ℂ) (w : ℂ) :
    Measurable (fun b : J→ℝ ↦ crossoverArcPhysicalSignedWindingMoment k b a g w) := by
  let W := (k+1:ℝ)
  let : IsProbabilityMeasure (expMeasure W) := isProbabilityMeasure_expMeasure (by unfold W; positivity)
  let ν := Measure.pi (fun _ : J ↦ expMeasure W)
  let r (x : ((J→ℝ)×(J→ℝ))×(J→ℝ)) (i : J) := (x.2 i:ℂ)
  have hr : Measurable r := measurable_pi_iff.mpr fun i ↦
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  have hb : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦ x.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦ x.1.2) := measurable_snd.comp measurable_fst
  have hM := measurable_crossoverArcCenteredCompanionMatrix hL a g w hb hy hr
  have hD : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦
      (crossoverArcCenteredCompanionMatrix x.1.1 x.1.2 a g w (r x)).det) :=
    continuous_id.matrix_det.measurable.comp hM
  have hP : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦ ∏ i : J,
      (((‖a i+w*g i‖^2:ℝ):ℂ)+crossoverRankOneAngularFactor (x.1.2 (Prev i)) (x.1.2 i)*r x i)^k) := by
    apply Finset.measurable_prod
    intro i _
    have hp : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦ x.1.2 (Prev i)) := (measurable_pi_apply _).comp hy
    have hx : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦ x.1.2 i) := (measurable_pi_apply _).comp hy
    have hri : Measurable (fun x : ((J→ℝ)×(J→ℝ))×(J→ℝ) ↦ r x i) := (measurable_pi_apply i).comp hr
    unfold crossoverRankOneAngularFactor
    fun_prop
  have hF : StronglyMeasurable (Function.uncurry (fun (p : (J→ℝ)×(J→ℝ)) r ↦
      crossoverArcCenteredCompanionRadialIntegrand k p.1 p.2 a g w r)) := (hP.mul hD).stronglyMeasurable
  have hI := (hF.integral_prod_right' (ν:=ν)).measurable
  have hJac : Measurable (crossoverArcCompanionRadialJacobian (l:=l)) := by
    unfold crossoverArcCompanionRadialJacobian
    have hJ := Complex.continuous_ofReal.measurable.comp
      (continuous_crossoverRankOnePhysicalReciprocalJacobian (l:=l)).measurable
    exact (hJ.const_mul _).mul_const _
  unfold crossoverArcPhysicalSignedWindingMoment
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro m _
  let C := crossoverRankOneOpenWindingChart (l:=l) m
  let μ :=  (volume : Measure (Fin l→ℝ)).restrict C
  let H (x : (J→ℝ)×(Fin l→ℝ)) : (J→ℝ)×(J→ℝ) := (x.1,crossoverRankOneRealWindingArray m x.2)
  have hH : Measurable H := measurable_fst.prodMk
    ((continuous_crossoverRankOneRealWindingArray m).measurable.comp measurable_snd)
  have hAll := (hJac.comp measurable_fst).mul (hI.comp hH)
  exact ((Measurable.stronglyMeasurable hAll).integral_prod_right' (ν:=μ)).measurable

end NHBandPoisson
