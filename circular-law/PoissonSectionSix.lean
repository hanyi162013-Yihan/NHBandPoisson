module

public import PoissonThreeColumns
public import NHBandPoisson.PoissonColumnOverlap
public import NHBandPoisson.PoissonColumnMultiple
public import NHBandPoisson.RevisedCoreExponentialCut
public import NHBandPoisson.RevisedOpenComparison
public import NHBandPoisson.RevisedRingComparison

/-! Both regimes in Section 6.1, and the application of the exponential
comparison to the full collection of column estimates for Theorem 1.3. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Asymptotics
open scoped ENNReal Topology

namespace NHBandPoisson

/-- Lemma 6.2. In the second regime it suffices that rm tends to zero.
Each estimate is uniform over the locations of the disks. -/
theorem poisson_lemma6_2 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ ∧ OpenFarMultipleHit δ :=
  ⟨poisson_open_multiple_hit hδ hδ',openFarMultipleHit hδ hδ'⟩

/-- One threshold works for both regimes. For any fixed accuracy
the choice of regime may depend on the path and the disk. -/
theorem poisson_lemma6_2_uniform {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ W n : ℕ, 0 < W → ∀ z : ℂ, ∀ r > 0, ball z r ⊆ bulk (δ/2) →
      let m := ((W*n:ℕ):ℝ)
      ((M ≤ W ∧ W ≤ n ∧ n ≤ W^2 ∧ r*Real.sqrt m ≤ 1/(M:ℝ)) ∨
        (M ≤ n ∧ r*m ≤ 1/(M:ℝ))) →
      Integrable (fun X : BandMatrix W n ↦ multipleHitCount (eigenvalueCountIn X (ball z r):ℝ))
        (openMatrixLaw W n) ∧
      expectedOpenDiskMultipleHit W n z r ≤ ε*m*(Real.pi*r^2) := by
  obtain ⟨near,far⟩ := poisson_lemma6_2 hδ hδ'
  obtain ⟨η,hη,N,hN⟩ := near ε hε
  obtain ⟨J,hJ,hJ'⟩ := far ε hε
  have ht : Tendsto (fun M : ℕ ↦ 1/(M:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_div] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨M,hm,hval⟩ := ((eventually_ge_atTop (max N J)).and (ht.eventually_le_const hη)).exists
  have hj : J ≤ M := (le_max_right _ _).trans hm
  refine ⟨M,hJ.trans_le hj,?_⟩
  intro W n hw z r hr hz m h
  refine ⟨integrable_openDiskMultipleHit W n z r,?_⟩
  rcases h with ⟨hW,hn,hn',h⟩|⟨hn,h⟩
  · exact hN W n (by omega) hn hn' z r hr hz (h.trans hval)
  · exact hJ' W n hw (hj.trans hn) z r hr hz (h.trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj)))

/-- Moving disks may alternate between regimes. The criterion tests
every fixed threshold eventually, without choosing a subsequence. -/
theorem poisson_lemma6_2_mixed {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W n : ℕ → ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ}
    (hw : ∀ᶠ j in atTop, 0 < W j)
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk δ)
    (hsmall : ∀ M : ℕ, 0 < M → ∀ᶠ j in atTop,
      let m := ((W j*n j:ℕ):ℝ)
      (M ≤ W j ∧ W j ≤ n j ∧ n j ≤ (W j)^2 ∧ r j * Real.sqrt m ≤ 1/(M:ℝ)) ∨
      (M ≤ n j ∧ r j * m ≤ 1/(M:ℝ))) :
    (fun j ↦ expectedOpenDiskMultipleHit (W j) (n j) (z j) (r j)) =o[atTop]
      (fun j ↦ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)) := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨M,hM,h⟩ := poisson_lemma6_2_uniform hδ hδ' hε
  filter_upwards [hw,hball,hsmall M hM] with j hw' hb hh
  have hu : ball (z j) (r j) ⊆ bulk (δ/2) :=
    fun _ hx ↦ le_trans (hb.2 hx) (by linarith : 1-δ ≤ 1-δ/2)
  rw [Real.norm_of_nonneg (expectedOpenDiskMultipleHit_nonneg _ _ _ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)),← mul_assoc]
  exact (h _ _ hw' _ _ hb.1 hu hh).2

theorem poisson_lemma6_2_moving {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W n : ℕ → ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ}
    (hball : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk δ)
    (h : (Tendsto W atTop atTop ∧ (∀ᶠ j in atTop, W j ≤ n j ∧ n j ≤ (W j)^2) ∧
        Tendsto (fun j ↦ r j * Real.sqrt ((W j*n j:ℕ):ℝ)) atTop (𝓝 0)) ∨
      ((∀ᶠ j in atTop, 0 < W j) ∧ Tendsto n atTop atTop ∧
        Tendsto (fun j ↦ r j * ((W j*n j:ℕ):ℝ)) atTop (𝓝 0))) :
    (∀ j, Integrable (fun A : BandMatrix (W j) (n j) ↦
      multipleHitCount (eigenvalueCountIn A (ball (z j) (r j)):ℝ)) (openMatrixLaw (W j) (n j))) ∧
    (fun j ↦ ∫ A : BandMatrix (W j) (n j),
      multipleHitCount (eigenvalueCountIn A (ball (z j) (r j)):ℝ) ∂openMatrixLaw (W j) (n j))
      =o[atTop] (fun j ↦ ((W j*n j:ℕ):ℝ)*(Real.pi*(r j)^2)) := by
  have hball' : ∀ᶠ j in atTop, 0 < r j ∧ ball (z j) (r j) ⊆ bulk (δ/2) :=
    hball.mono fun _ hj ↦ ⟨hj.1,fun _ hx ↦ le_trans (hj.2 hx) (by linarith : 1-δ ≤ 1-δ/2)⟩
  refine ⟨fun _ ↦ integrable_openDiskMultipleHit _ _ _ _,?_⟩
  rcases h with ⟨hW,hn,hr⟩|⟨hW,hn,hr⟩
  · exact (poisson_lemma6_2 hδ hδ').1.isLittleO hball' hW hn hr
  · exact (poisson_lemma6_2 hδ hδ').2.isLittleO hball' hW hn hr

/-- The quantitative version of (6.4) eliminates the additive remainder
in the near-cut hypothesis. This gives another proof of all five
column estimates, retaining the previous result in PoissonFullRange. -/
theorem poisson_column_estimates_exponential : PoissonColumnEstimates :=
  poisson_estimates_of_three_columns RevisedRing.ringColumnComparison
    RevisedOpen.openColumnComparison poisson_near_column_decay_exponential

end NHBandPoisson

