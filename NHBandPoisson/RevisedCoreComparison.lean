module

public import NHBandPoisson.RevisedCorePath
public import NHBandPoisson.RevisedCoreExceptional

/-! Section 6.2, Step 3. Two ring estimates at the intermediate blocks
and the interior estimate for the difference give the L¹ comparison.
Only ordinary, unweighted deleted-row ratios occur on the path. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {W L : ℕ}

/-- The two arcs run from the source to the opposite intermediate block.
On the third interval the two columns solve the same inhomogeneous system,
so the difference satisfies the homogeneous equations. -/
def RevisedCorePropagation (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a b : Fin (P.leafLength j)) (w : ℂ)
    (ε B : ℝ) : Prop :=
  let X k := revisedCoreNorm (P.leafSiteEmbedding W j) i k w
  let Q k A := revisedCoreNorm (Function.Embedding.refl _) i k w (revisedCoreLeaf P j A)
  let d := revisedCoreDifference P j i w
  let μ := matrixLaw W L
  μ {t | ε * (X i.1 t + X b t) < X a t} ≤ ENNReal.ofReal (B * ε^3) ∧
  μ {t | ε * (X i.1 t + X a t) < X b t} ≤ ENNReal.ofReal (B * ε^3) ∧
  μ {t | ε * (X a t + X b t + Q a t + Q b t) < d t} ≤ ENNReal.ofReal (B * ε^3)

def revisedCoreConstant (C B : ℝ) :=
  1 + 2 * revisedCoreMoment + 2 * (9 * Real.sqrt 3 * C) + 2 * (3 * B)

theorem revisedCoreConstant_nonneg {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ revisedCoreConstant C B := by
  have := revisedCoreMoment_pos
  unfold revisedCoreConstant
  positivity

set_option maxHeartbeats 900000 in
theorem revisedCore_comparison (hW : 0 < W) (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (a b : Fin (P.leafLength j)) (w : ℂ)
    {C B ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hε : 0 < ε) (hsmall : ε ≤ 1/3)
    (hRatio : ∀ k : Fin (P.leafLength j),
      (∫⁻ Q, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate Q w i))
        ∂openMatrixLaw W (P.leafLength j)) ≤ ENNReal.ofReal C)
    (hProp : RevisedCorePropagation P j i a b w ε B) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal (revisedCoreConstant C B * ε) := by
  let X k := revisedCoreNorm (P.leafSiteEmbedding W j) i k w
  let Q k A := revisedCoreNorm (Function.Embedding.refl _) i k w (revisedCoreLeaf P j A)
  let d := revisedCoreDifference P j i w
  have hx k : ∀ t, 0 ≤ X k t := revisedCoreNorm_nonneg _ _ _ _
  have hq k : ∀ t, 0 ≤ Q k t := fun _ ↦ revisedCoreNorm_nonneg _ _ _ _ _
  have mx k : Measurable (X k) := measurable_revisedCoreNorm _ _ _ _
  have mq k : Measurable (Q k) := (measurable_revisedCoreNorm _ _ _ _).comp
    (measurePreserving_revisedCoreLeaf W P j).measurable
  have hEnd k := revisedCoreLeaf_window hW P j i k w hC (fun k _ ↦ hRatio k)
  obtain ⟨S,hS,hgood⟩ := revisedCore_propagate (matrixLaw W L) (X i.1) (X a) (X b)
    (Q a) (Q b) d (hx _) (hx _) (hx _) hε hsmall hB hProp.1 hProp.2.1 hProp.2.2
  exact revisedCore_interpolate (matrixLaw W L) (X i.1) (Q i.1) (Q a) (Q b) d
    (hx _) (hq _) (hq _) (hq _) (mx _) (mq _) (mq _) (mq _)
    (by positivity : 0 ≤ 9 * Real.sqrt 3 * C) (by positivity : 0 ≤ 3*B) hε
    (revisedCoreNorm_ring_moment hW P j i w) (revisedCoreNorm_leaf_moment hW P j i w)
    (hEnd a) (hEnd b) (revisedCoreDifference_le P j i w) S hS hgood

/-- Use the exponential part of the comparison with a smaller exponent.
A cubic power of this tolerance covers a W⁻³ exceptional probability. -/
def revisedCoreTolerance (W r : ℕ) (d : ℝ) :=
  Real.exp (-d * (r:ℝ) / W) + 1 / (W:ℝ)

theorem revisedCoreTolerance_pos (W r : ℕ) (d : ℝ) :
    0 < revisedCoreTolerance W r d := by
  unfold revisedCoreTolerance
  positivity

theorem tendsto_revisedCoreTolerance {W L : ℕ→ℕ} (hW : ∀ n, 1 ≤ W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3 ≤ (W n:ℝ))
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n ↦ revisedCoreTolerance (W n) (poissonCoreDepth (W n) (L n)) d)
      atTop (𝓝 0) := by
  have hDepth := (tendsto_poissonCoreDepth_div_width hW hb).const_mul_atTop hd
  have hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_width_of_poissonAspectRoot_near hb hNear)
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hDepth).add
    (tendsto_inv_atTop_zero.comp hWidth)
  simpa only [revisedCoreTolerance,Function.comp_def,neg_mul,neg_div,mul_div_assoc,one_div,
    add_zero] using ht

/-- The precise finite-size propagation problem. Its statements concern
three tail probabilities for fixed columns at a fixed spectral parameter.
The choice of partition, moving center and scaling limit is handled below. -/
def RevisedCorePropagationEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ B ≥ 0, ∃ M : ℕ, ∀ W L r : ℕ,
    M ≤ W → 1 ≤ W → W ≤ L → L ≤ W^2 → M * W ≤ r →
    ∀ (P : OpenPathPartition L) (j : P.Leaf), W ≤ P.leafLength j →
    ∀ i : Site W (P.leafLength j), 3*r ≤ i.1.val → i.1.val + 3*r < P.leafLength j →
    ∀ w ∈ bulk δ, ∃ a b : Fin (P.leafLength j), i.1.val = a.val + r ∧
      b.val = i.1.val + r ∧ RevisedCorePropagation P j i a b w (revisedCoreTolerance W r d) B

end NHBandPoisson
