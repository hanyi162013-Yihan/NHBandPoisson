module

public import NHBandPoisson.CrossoverPositivePairCoercivity
public import NHBandPoisson.GinibreFrameClippedTilt
public import NHBandPoisson.CrossoverScalarAngularAction

/-! The coercive pair action has the scalar cyclic precision in
each real coordinate and a smooth cubic remainder in the chart. -/

@[expose] public noncomputable section

open Matrix Asymptotics Filter
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "E" => EuclideanSpace ℝ (Fin 2 × K)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def crossoverPositivePairSymmetricRemainder (q : ℝ) (p : X × X) : ℝ :=
  ginibreFramePairRemainder q p + ((1-q)/3) *
    (ginibreFrameLogGramCoboundary p.1 - ginibreFrameLogGramCoboundary p.2)

def crossoverPositivePairCoordinateRemainder (q : ℝ) (z : E) : ℝ :=
  crossoverPositivePairSymmetricRemainder q (ginibreFramePairComponentMap k z)

theorem crossoverPositivePairCoordinateRemainder_affine (q : ℝ) (z : E) :
    crossoverPositivePairCoordinateRemainder q z =
      (1-q)*crossoverPositivePairCoordinateRemainder 0 z +
        q*crossoverPositivePairCoordinateRemainder 1 z := by
  have h := ginibreFrameCoordinateRemainder_eq_affine q z
  simp only [ginibreFrameCoordinateRemainder] at h
  unfold crossoverPositivePairCoordinateRemainder crossoverPositivePairSymmetricRemainder
  rw [h]
  ring

theorem contDiffAt_crossoverPositivePairCoordinateRemainder (q : ℝ) :
    ContDiffAt ℝ ⊤ (crossoverPositivePairCoordinateRemainder (k := k) q) 0 := by
  let T := ginibreFramePairComponentMap k
  have hT : T 0 = 0 := T.map_zero
  have hs : ContDiffAt ℝ ⊤ (ginibreFrameLogGramCoboundary (k := k)) (0:X) :=
    contDiffAt_ginibreFrameLogGramCoboundary
  have hF : ContDiffAt ℝ ⊤ (fun p : X × X ↦ ginibreFrameLogGramCoboundary p.1) 0 :=
    hs.comp (0:X×X) contDiffAt_fst
  have hS : ContDiffAt ℝ ⊤ (fun p : X × X ↦ ginibreFrameLogGramCoboundary p.2) 0 :=
    hs.comp (0:X×X) contDiffAt_snd
  have h : ContDiffAt ℝ ⊤ (crossoverPositivePairSymmetricRemainder (k := k) q) 0 :=
    (contDiffAt_ginibreFramePairRemainder q ⊤).add (contDiffAt_const.mul (hF.sub hS))
  have h' : ContDiffAt ℝ ⊤ (crossoverPositivePairSymmetricRemainder (k := k) q) (T 0) := by
    simpa only [hT] using h
  exact h'.comp 0 T.contDiff.contDiffAt

theorem isBigO_crossoverPositivePairCoordinateRemainder {q : ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) :
    crossoverPositivePairCoordinateRemainder (k := k) q =O[𝓝 (0:E)] (fun z ↦ ‖z‖^3) := by
  let T := ginibreFramePairComponentMap k
  have hT : Tendsto T (𝓝 (0:E)) (𝓝 (0:X×X)) := by
    rw [← T.map_zero]
    exact T.continuous.continuousAt
  have hφ (f : X × X → X) (hf : Tendsto f (𝓝 (0:X×X)) (𝓝 (0:X)))
      (hNorm : ∀ p, ‖f p‖ ≤ ‖p‖) :
      (fun p ↦ ginibreFrameLogGramCoboundary (f p)) =O[𝓝 (0:X×X)] (fun p ↦ ‖p‖^3) := by
    refine (isBigO_ginibreFrameLogGramCoboundary.comp_tendsto hf).trans (IsBigO.of_bound 1 ?_)
    filter_upwards with p
    simp only [Function.comp_apply,one_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm p) 3
  have h₁ := hφ Prod.fst continuous_fst.continuousAt norm_fst_le
  have h₂ := hφ Prod.snd continuous_snd.continuousAt norm_snd_le
  have hR : crossoverPositivePairSymmetricRemainder q =O[𝓝 (0:X×X)] (fun p ↦ ‖p‖^3) :=
    (isBigO_ginibreFramePairRemainder hq hQ).add ((h₁.sub h₂).const_mul_left ((1-q)/3))
  refine (hR.comp_tendsto hT).trans (IsBigO.of_bound (‖T‖^3) ?_)
  filter_upwards with z
  simp only [Function.comp_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z) 3).trans_eq (mul_pow _ _ _)

theorem crossoverPositivePairAction_eq_quadratic_add_remainder
    (q : ℝ) (x y : X) :
    crossoverPositivePairAction q x y =
      (∑ a : K, crossoverScalarActionQuadratic q
        (ginibreHermitianTangentComponent y a) (ginibreHermitianTangentComponent x a)) +
      crossoverPositivePairSymmetricRemainder q (x,y) := by
  let Y := hermitianMatrixOfCoordinates y
  let Z := hermitianMatrixOfCoordinates x
  have hSq {B : M} (hB : B.IsHermitian) : (B*B).trace.re=ginibreComplexFrobeniusSq B := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re,hB.eq]
  have hY : Y.IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have hZ : Z.IsHermitian := isHermitian_hermitianMatrixOfCoordinates _
  have hDiff : Z-Y=hermitianMatrixOfCoordinates (x-y) :=
    ((hermitianMatrixOfCoordinatesLinear (k+1)).map_sub _ _).symm
  have hQ :
      (∑ a : K, crossoverScalarActionQuadratic q
        (ginibreHermitianTangentComponent y a) (ginibreHermitianTangentComponent x a)) =
      ((1-q)/6)*((Z*Z).trace.re+(Y*Y).trace.re)+((2*q-1)/18)*((Z-Y)*(Z-Y)).trace.re := by
    rw [hSq hY,hSq hZ,hSq (hZ.sub hY),hDiff]
    simp only [Y,Z,ginibreHermitianFrobeniusSq_eq_component,ginibreHermitianTangentComponent_sub]
    rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold crossoverScalarActionQuadratic
    ring
  have hTrace : (ginibreFramePairRightDeviation y).trace.re =
      (ginibreFramePairLeftDeviation y).trace.re := by
    unfold ginibreFramePairRightDeviation ginibreFramePairLeftDeviation
    rw [Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm (ginibreFrameTriangular y)ᴴ]
  have hLog (v : X) : (1:M)+ginibreFramePairLeftDeviation v = crossoverFrameLeftGram v := by
    unfold ginibreFramePairLeftDeviation crossoverFrameLeftGram
    exact add_sub_cancel _ _
  rw [hQ]
  unfold crossoverPositivePairAction crossoverPositivePairSymmetricRemainder
    ginibreFramePairRemainder ginibreFramePairTangentModel ginibreFrameLogGramCoboundary
  simp only [hTrace,hLog]
  dsimp only [Y,Z]
  ring

end NHBandPoisson
