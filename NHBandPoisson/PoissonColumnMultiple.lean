module

public import NHBandPoisson.PoissonColumnMultipleBound
public import NHBandPoisson.PoissonNearPathErrors

/-! The sequence form of Lemma 6.2 for disks with moving centers and
radii. The two uniform estimates imply little-o bounds for the actual
Gaussian expectations, hence also convergence of normalized means. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Asymptotics
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ} {W n : ℕ → ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ}

private theorem poisson_column_multiple_small
    (h : ∀ ε > 0, ∀ᶠ j in atTop,
      expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j) ≤
        ε*((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)) :
    (fun j ↦ expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j)) =o[atTop]
      (fun j ↦ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [h ε hε] with j hj
  rw [Real.norm_of_nonneg (expectedOpenDiskMultipleHit_nonneg _ _ _ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)),← mul_assoc]
  exact hj

theorem OpenNearMultipleHit.isLittleO (h : OpenNearMultipleHit δ)
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk (δ/2))
    (hW : Tendsto W atTop atTop) (hn : ∀ᶠ j in atTop, W j ≤ n j ∧ n j ≤ (W j)^2)
    (hr : Tendsto (fun j ↦ r j * Real.sqrt ((W j*n j:ℕ):ℝ)) atTop (𝓝 0)) :
    (fun j ↦ expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j)) =o[atTop]
      (fun j ↦ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)) := by
  apply poisson_column_multiple_small
  intro ε hε
  obtain ⟨η,hη,M,hM⟩ := h ε hε
  filter_upwards [hball,hW.eventually_ge_atTop M,hn,hr.eventually_le_const hη]
    with j hj hw hsize hr'
  exact hM _ _ hw hsize.1 hsize.2 _ _ hj.1 hj.2 hr'

theorem OpenNearMultipleHit.tendsto (h : OpenNearMultipleHit δ)
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk (δ/2))
    (hW : Tendsto W atTop atTop) (hn : ∀ᶠ j in atTop, W j ≤ n j ∧ n j ≤ (W j)^2)
    (hr : Tendsto (fun j ↦ r j * Real.sqrt ((W j*n j:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j) /
      (((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2))) atTop (𝓝 0) :=
  (h.isLittleO hball hW hn hr).tendsto_div_nhds_zero

theorem OpenFarMultipleHit.isLittleO (h : OpenFarMultipleHit δ)
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk (δ/2))
    (hW : ∀ᶠ j in atTop, 0 < W j) (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun j ↦ r j * ((W j*n j:ℕ):ℝ)) atTop (𝓝 0)) :
    (fun j ↦ expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j)) =o[atTop]
      (fun j ↦ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)) := by
  apply poisson_column_multiple_small
  intro ε hε
  obtain ⟨M,hM,hbound⟩ := h ε hε
  filter_upwards [hball,hW,hn.eventually_ge_atTop M,hr.eventually_le_const (by positivity : 0 < 1/(M:ℝ))]
    with j hj hw hsize hr'
  exact hbound _ _ hw hsize _ _ hj.1 hj.2 hr'

theorem OpenFarMultipleHit.tendsto (h : OpenFarMultipleHit δ)
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk (δ/2))
    (hW : ∀ᶠ j in atTop, 0 < W j) (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun j ↦ r j * ((W j*n j:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j) /
      (((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2))) atTop (𝓝 0) :=
  (h.isLittleO hball hW hn hr).tendsto_div_nhds_zero

/-- Lemma 6.2(ii) for arbitrary disks in the stated bulk. It suffices
that the radius times the number of sites tends to zero. -/
theorem poisson_column_multiple_far_tendsto (hδ : 0 < δ) (hδ' : δ < 1)
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk δ)
    (hW : ∀ᶠ j in atTop, 0 < W j) (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun j ↦ r j * ((W j*n j:ℕ):ℝ)) atTop (𝓝 0)) :
    (∀ j, Integrable (fun A : BandMatrix (W j) (n j) ↦
        multipleHitCount (eigenvalueCountIn A (ball (z j) (r j)):ℝ)) (openMatrixLaw (W j) (n j))) ∧
    Tendsto (fun j ↦ (∫ A : BandMatrix (W j) (n j),
        multipleHitCount (eigenvalueCountIn A (ball (z j) (r j)):ℝ) ∂openMatrixLaw (W j) (n j)) /
        (((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2))) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ integrable_openDiskMultipleHit _ _ _ _,(openFarMultipleHit hδ hδ').tendsto ?_ hW hn hr⟩
  filter_upwards [hball] with j hj
  exact ⟨hj.1,fun _ hx ↦ le_trans (hj.2 hx) (by linarith : 1-δ ≤ 1-δ/2)⟩

end NHBandPoisson
