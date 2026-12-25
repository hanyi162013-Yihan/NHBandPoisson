module

public import NHBandPoisson.ExpandedQUEContinuity
public import NHBandPoisson.GinibreRightPalmQUE
public import NHBandPoisson.RingWindowOriginProfileTotalVariation

/-! The pointwise law in (1.4). Both sides are continuous versions of the
conditional eigenline law. The estimates therefore include the exceptional
spectral parameters left open by an almost everywhere disintegration. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory Matrix.Norms.L2Operator

namespace NHBandPoisson

/-- The two projective laws in Definition 2.1, indexed by the actual dimensions.
The zero-dimensional cases are unused. -/
def expandedQUEKernel : (W L : ℕ) → Bool → Kernel ℂ (BandMatrix W L)
  | m+1, k+1, true => leftPointwiseEigenlineKernel m k
  | m+1, k+1, false => rightPointwiseEigenlineKernel m k
  | 0, _, _ => 0
  | _, 0, _ => 0

variable {W L : ℕ}

theorem expandedQUEKernel_left (hW : 1 ≤ W) (hL : 1 ≤ L) (z : ℂ) :
    expandedQUEKernel W L true z = expandedQUEKernel W L false (Complex.conjCLE z) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hW
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hL
  rfl

theorem expandedQUEKernel_law (hW : 2 ≤ W) (hL : 4 ≤ L) (left : Bool) :
    IsMarkovKernel (expandedQUEKernel W L left) ∧
    orientedRingEigenpairCountingMeasure W L left =
      (expectedSpectrum (matrixLaw W L)) ⊗ₘ (expandedQUEKernel W L left) ∧
    ∀ z : ℂ, Tendsto (fun w ↦ tvDist (expandedQUEKernel W L left w)
      (expandedQUEKernel W L left z)) (𝓝 z) (𝓝 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hW
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ L by omega)
  have heq : expandedQUEKernel (m+2) (k+1) left =
      orientedRingPointwiseEigenlineKernel m k left := by cases left <;> rfl
  rw [heq]
  exact ⟨isMarkovKernel_orientedRingPointwiseEigenlineKernel m k hL left,
    orientedRingEigenpairCountingMeasure_eq_compProd m k hL left,
    tendsto_tvDist_orientedRingPointwiseEigenlineKernel_spectral_at m k hL left⟩

theorem expandedQUE_right_transfer {n l : ℕ} (hW : 2 ≤ 1+n) (hL : 4 ≤ l+1)
    {δ δ' : ℝ} (hδ : δ < δ') (hd : ∀ z ∈ bulk δ, 0 < crossoverRankOneSpectralDensity l n z)
    (f : BandMatrix (1+n) (l+1) → ℝ) (hf : Measurable f)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ z ∈ bulk δ,
      let d := crossoverRankOneRingLayout l n
      let q := schurFlagRingPivots d (by omega : 1≤1+n)
      let Q := ginibreRankOneFullHaarPalm d q z
      IsProbabilityMeasure Q ∧ eLpNorm (fun x ↦ f x.2) p Q ≤ C)
    {z : ℂ} (hz : z ∈ bulk δ') :
    eLpNorm f p (expandedQUEKernel (1+n) (l+1) false z) ≤ C := by
  let d := crossoverRankOneRingLayout l n
  let q := schurFlagRingPivots d (by omega : 1≤1+n)
  let μ := expectedSpectrum (matrixLaw (1+n) (l+1))
  have hμ (z : ℂ) (r : ℝ) (hr : 0 < r) : 0 < μ (ball z r) :=
    (ENNReal.toReal_pos_iff.mp (show 0 < μ.real (ball z r) from
      expectedSpectrum_matrixLaw_real_ball_pos (by omega) l.succ_pos z hr)).1
  obtain ⟨hK,hCount,hTV⟩ := expandedQUEKernel_law hW hL false
  refine expandedQUE_eLpNorm_of_palm hμ hTV hδ f hf hp hp'
    (ginibreRankOneFullHaarPalm d q) (fun z ↦ ENNReal.ofReal (crossoverRankOneSpectralDensity l n z))
    ?_ hC h hz
  intro B hB hBulk g hg
  unfold μ
  rw [← hCount]
  exact lintegral_ginibreOriginalRightCount_on_eq_HaarPalm l n B hB
    (fun z hz ↦ hd z (hBulk hz)) g hg

end NHBandPoisson
