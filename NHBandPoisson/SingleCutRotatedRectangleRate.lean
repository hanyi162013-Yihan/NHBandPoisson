module

public import NHBandPoisson.SingleCutRegularWindowRate
public import NHBandPoisson.RotatedRectangleFrontierArea

/-! A quantitative single-cut comparison for joint counts in rotated
rectangles. The rectangles may vary and may overlap. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

def BulkCutPairRotatedRectangleCountRate (I : Type*) [Fintype I] (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop → SingleCutBandwidthScale W L →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (φ : I→Circle) (a b c d : I→ℝ),
        (∀ i,-R≤a i ∧ a i≤b i ∧ b i≤R ∧ -R≤c i ∧ c i≤d i ∧ d i≤R) →
        ∀ S : Set (I→ℕ),
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        let B := fun i ↦ (rotation (φ i)) ⁻¹' planarRectangle (a i) (b i) (c i) (d i)
        |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
          (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S|≤
          C*singleCutBandwidthRatio (W n) (W n*L n)

theorem bulkCutPairRotatedRectangleCountRate_of_regular {I : Type*} [Fintype I] {ν : ℕ→ℂ→ℝ}
    (hRegular : BulkCutPairRegularWindowCountRate I ν) :
    BulkCutPairRotatedRectangleCountRate I ν := by
  intro δ R hδ hδ' hR
  obtain ⟨C,hC,hRate⟩ := hRegular δ (2*R) (16*(R+1)) hδ hδ' (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [hRate W L hW hL hN hScale] with n hn z hz φ a b c d hSide S s B
  have hB (i : I) : MeasurableSet (B i) :=
    (measurableSet_planarRectangle _ _ _ _).preimage (rotation (φ i)).continuous.measurable
  have hBR (i : I) : B i⊆closedBall (0:ℂ) (2*R) := by
    obtain ⟨ha,_,hb,hc,_,hd⟩ := hSide i
    exact rotatedRectangle_subset_closedBall ha hb hc hd
  have hP (i : I) (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
      volume.real (thickening r (frontier (B i)))≤(16*(R+1))*r := by
    obtain ⟨ha,hab,hb,hc,hcd,hd⟩ := hSide i
    have he := volumeReal_thickening_frontier_rotatedRectangle_le (φ i) hab hcd hr.1.le
    refine he.trans ?_
    calc
      _≤4*r*(4*R+4) := mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hc,hd,hr.2]) (mul_nonneg (by norm_num) hr.1.le)
      _=_ := by ring
  exact hn z hz B hB hBR hP S

end NHBandPoisson
