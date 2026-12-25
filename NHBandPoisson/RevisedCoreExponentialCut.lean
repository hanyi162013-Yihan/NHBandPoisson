module

public import NHBandPoisson.RevisedCoreExponentialComparison
public import NHBandPoisson.PoissonResidueMean

/-! Use the exponential form of (6.4) directly on the scaled disks in
Section 7.3. The bound is uniform in the path, source site and argument
of the resolvent. It gives the column hypothesis with D = 0. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson




theorem poisson_cut_column_exponential {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ C ≥ 0, ∀ W L : ℕ, 1 ≤ W → L ≤ W^2 → ∀ P : OpenPathPartition L,
    ∀ j : P.Leaf, ∀ i ∈ poissonPathCore W L (P.leafLength j),
    ∀ z : ℂ, ∀ t : ℝ, ∀ u : ℂ, z + u/t ∈ bulk δ →
    (∫⁻ X, P.poissonLeafColumn j i z t X u ∂matrixLaw W L) ≤
      ENNReal.ofReal (C*Real.exp (-d*(poissonCoreDepth W L:ℝ)/W)) := by
  obtain ⟨d,hd,C,hC,h⟩ := revisedCore_exponential_leaf δ hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L hw hl P j i hi z t u hu
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hi).2
  simp_rw [poissonLeafColumn_eq_revisedCoreDifference]
  exact h W L _ hw hl P j i ha hb _ hu

theorem poisson_near_column_decay_exponential : PoissonNearColumnDecay := by
  intro δ W L z P hCut R _
  obtain ⟨d,hd,C,hC,h⟩ := poisson_cut_column_exponential
    (half_pos hCut.delta_pos) (by linarith [hCut.delta_lt])
  refine ⟨d,hd,C,hC,0,le_rfl,?_⟩
  filter_upwards [revisedCoreCutScale_bulk hCut R,hCut.aspect.eventually_ge_atTop 2]
    with n hz hsize j i hi u hu
  obtain ⟨_,_,hL,_⟩ := poissonNearBlocks_bounds (hCut.width n) hsize (hCut.near n)
  rw [zero_div,add_zero]
  exact h _ _ (hCut.width n) hL (P n) j i hi _ _ _ (hz u hu)

/-- After integration over the scaled test disk the same exponential
controls the expected number of unmatched isolated good poles. -/
theorem poisson_cut_miss_exponential {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ C ≥ 0, ∀ W L : ℕ, 1 ≤ W → L ≤ W^2 → ∀ P : OpenPathPartition L,
    ∀ z : ℂ, ∀ t R ρ c : ℝ, (∀ u ∈ ball (0:ℂ) (R+1), z + u/t ∈ bulk δ) →
    (∫⁻ X, P.poissonMissBound (fun j ↦ poissonPathCore W L (P.leafLength j)) z t R ρ c X
        ∂matrixLaw W L) ≤
      ENNReal.ofReal ((Real.pi*ρ*t*Real.sqrt 3*c^2*W)⁻¹ * (((W*L:ℕ):ℝ) *
        (C*Real.exp (-d*Real.sqrt (poissonAspectRoot W L)) * volume.real (ball (0:ℂ) (R+1))))) := by
  obtain ⟨d,hd,C,hC,h⟩ := poisson_cut_column_exponential hδ hδ'
  refine ⟨d,hd,C,hC,?_⟩
  intro W L hw hl P z t R ρ c hu
  apply P.lintegral_poissonMissBound_le _ _ _ _ _ _ (by positivity)
  intro j i hi u hu'
  refine (h W L hw hl P j i hi z t u (hu u hu')).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.exp_le_exp,mul_div_assoc]
  exact mul_le_mul_of_nonpos_left (poissonCoreDepth_ge hw L) (by linarith)

end NHBandPoisson

