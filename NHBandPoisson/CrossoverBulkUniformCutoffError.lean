module

public import NHBandPoisson.CrossoverBulkDividedCutoffError
public import NHBandPoisson.CrossoverMovingOffsetConvergence

/-! The cutoff error converges locally uniformly on bounded sets
of traceless microscopic offsets. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G


theorem exists_tendstoLocallyUniformly_crossoverBulkDivided_cutoffError
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r L : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hL : Tendsto L atTop atTop)
    (hSize : ∀ n,0<L n) (hRank : ∀ n,k+1<r n+1)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    {V : ℝ} (hV : 0≤V) :
    let l n := 1+L n
    let W n := r n+1
    let p n := W n-(k+1)
    let q n := ‖a n‖^2
    ∃ RMax : ℝ,0<RMax ∧
      ∀ rGram R b : ℝ,0<rGram → 0<R → R≤RMax → 0<b →
      (∀ᶠ n in atTop,MeasurableSet (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)) →
      ∀ (m : ℕ→ℕ) (e : ∀ n,(F⊕Fin (m n))≃Site (k+1+p n) (l n+1))
        (i₀ : ∀ n,SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport (e n))),
      let D := {d : F→ℂ // ‖d‖≤V ∧ (Matrix.diagonal d).trace=0}
      let z (n : ℕ) (d : D) (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n:ℝ) (a n) (d.1 i)
      let χ n := crossoverBulkAngularHeightCutoff (crossoverBulkPhysicalAngularChart k (l n) (q n) R b)
      TendstoLocallyUniformly
        (fun (n : ℕ) (d : D) ↦
          (((schurFlagFiniteDividedDensity (e n) (i₀ n) (z n d)).toReal:ℂ)-
            ginibreSchurHaarTranslatedDividedValue (e n) (i₀ n) (z n d) rGram (χ n))/
          (ginibreMicroscopicDividedScale (k+1) (W n*(l n+1)):ℂ))
        (fun _ ↦ (0:ℂ)) atTop := by
  intro l W p q
  obtain ⟨RMax,hRMax,H⟩ := exists_tendsto_crossoverBulkDivided_cutoffError
    hδ hδ₁ hτ a a₀ ha hA hBulk r L hr hL hSize hRank hRatio hV
  refine ⟨RMax,hRMax,?_⟩
  intro rGram R b hrGram hR hRM hb hAR m e i₀ D z χ
  apply tendstoLocallyUniformly_of_movingOffset
  intro d dₙ hdₙ
  exact H rGram R b hrGram hR hRM hb hAR m e i₀ (fun n ↦ (dₙ n).1) (.of_forall fun n ↦ (dₙ n).2)

end NHBandPoisson
