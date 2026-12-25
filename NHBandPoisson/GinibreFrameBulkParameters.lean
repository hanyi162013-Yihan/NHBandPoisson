module

public import NHBandPoisson.GinibreFrameConditionalWeights

/-! The moment estimates use a common bulk parameter range and the
small parameter given by the square root of the length-to-width ratio. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

structure GinibreFrameBulkParameters (δ : ℝ) where
  sitesMinusOne : ℕ
  mark : ℝ
  width : ℝ
  mark_nonneg : 0≤mark
  mark_bulk : mark≤1-δ
  width_pos : 0<width
  ratio_le_one : (sitesMinusOne+1:ℝ)/width≤1

namespace GinibreFrameBulkParameters

variable {δ : ℝ}

def scale (p : GinibreFrameBulkParameters δ) : ℝ :=
  Real.sqrt ((p.sitesMinusOne+1:ℝ)/p.width)

theorem scale_pos (p : GinibreFrameBulkParameters δ) : 0<p.scale :=
  Real.sqrt_pos.mpr (div_pos (by positivity) p.width_pos)

theorem scale_le_one (p : GinibreFrameBulkParameters δ) : p.scale≤1 :=
  (Real.sqrt_le_sqrt p.ratio_le_one).trans_eq Real.sqrt_one

theorem scale_sq (p : GinibreFrameBulkParameters δ) : p.scale^2=(p.sitesMinusOne+1:ℝ)/p.width :=
  Real.sq_sqrt (div_nonneg (by positivity) p.width_pos.le)

abbrev TangentSamples (k : ℕ) (p : GinibreFrameBulkParameters δ) :=
  GinibreHermitianComponent k → RingIncrements (p.sitesMinusOne+1)

abbrev FrozenSamples (k : ℕ) (p : GinibreFrameBulkParameters δ) :=
  GinibreTangentFrozenComponent k → RingIncrements (p.sitesMinusOne+1)

abbrev ShearSamples (k : ℕ) (p : GinibreFrameBulkParameters δ) :=
  GinibreTangentShearComponent k → RingIncrements (p.sitesMinusOne+1)

def tangentLaw (k : ℕ) (p : GinibreFrameBulkParameters δ) : Measure (TangentSamples k p) :=
  ginibrePositiveFrameTangentGaussian k p.sitesMinusOne p.mark p.width

def frozenLaw (k : ℕ) (p : GinibreFrameBulkParameters δ) : Measure (FrozenSamples k p) :=
  Measure.pi (fun _ : GinibreTangentFrozenComponent k ↦
    (quadraticRingGaussianIncrementLaw p.mark p.width p.sitesMinusOne : Measure _))

def shearLaw (k : ℕ) (p : GinibreFrameBulkParameters δ) : Measure (ShearSamples k p) :=
  Measure.pi (fun _ : GinibreTangentShearComponent k ↦
    (quadraticRingGaussianIncrementLaw p.mark p.width p.sitesMinusOne : Measure _))

instance (k : ℕ) (p : GinibreFrameBulkParameters δ) : IsProbabilityMeasure (tangentLaw k p) := by
  unfold tangentLaw
  infer_instance

instance (k : ℕ) (p : GinibreFrameBulkParameters δ) : IsProbabilityMeasure (frozenLaw k p) := by
  unfold frozenLaw
  infer_instance

instance (k : ℕ) (p : GinibreFrameBulkParameters δ) : IsProbabilityMeasure (shearLaw k p) := by
  unfold shearLaw
  infer_instance

theorem measurePreserving_rowSplit (k : ℕ) (p : GinibreFrameBulkParameters δ) :
    MeasurePreserving (ginibreTangentRowSplit k p.sitesMinusOne) (tangentLaw (k+1) p)
      ((frozenLaw k p).prod (shearLaw k p)) :=
  measurePreserving_ginibreTangentRowSplit k p.sitesMinusOne p.mark p.width

theorem measurePreserving_frozen (k : ℕ) (p : GinibreFrameBulkParameters δ) :
    MeasurePreserving (fun x : TangentSamples (k+1) p ↦ (ginibreTangentRowSplit k p.sitesMinusOne x).1)
      (tangentLaw (k+1) p) (frozenLaw k p) :=
  (measurePreserving_fst (μ:=frozenLaw k p) (ν:=shearLaw k p)).comp (measurePreserving_rowSplit k p)

theorem measurePreserving_leading (k : ℕ) (p : GinibreFrameBulkParameters δ) :
    MeasurePreserving (ginibreTangentFrozenLeadingComponents (k:=k) (n:=p.sitesMinusOne))
      (frozenLaw k p) (tangentLaw k p) :=
  measurePreserving_ginibreTangentFrozenLeadingComponents p.mark p.width

end GinibreFrameBulkParameters

end NHBandPoisson
