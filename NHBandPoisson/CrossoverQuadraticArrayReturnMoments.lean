module

public import NHBandPoisson.CrossoverQuadraticArrayProposal

/-! The moments of the exact hierarchical return factor transfer to
the proposal path law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "B[" l "]" => RingIncrements (l+1)
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×(Fin (k+1)×Fin 2))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "P[" k "," l "]" => (U[k,l]×B[l])×D[k,l]

set_option maxHeartbeats 5900000 in
theorem lintegral_crossoverQuadraticArrayProposal
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤)
    (f : X[k+2]×ℝ→ℝ≥0∞) (hf : Measurable f) :
    let A := (crossoverQuadraticFrameArrayMeasure k l q W h).normalize
    let ρ := quadraticRingGaussianIncrementLaw q W l
    let ν := (crossoverQuadraticDriverLaw (k+1) l q W : Measure D[k,l])
    let T := crossoverQuadraticFrameRankMap (k+1) l q W
    (∫⁻ x,f x ∂(crossoverQuadraticArrayProposal k l q W h : Measure (X[k+2]×ℝ)))=
      ∫⁻ u,∫⁻ b,∫⁻ z,f (T u b z) ∂ν ∂ρ ∂(A:Measure U[k,l]) := by
  intro A ρ ν T
  let H := crossoverQuadraticArrayRankMap k l q W
  have hH := measurable_crossoverQuadraticArrayRankMap k l hq hδ hδ' hBulk hW
  let g (x : P[k,l]) := f (H x)
  have hg : Measurable g := hf.comp hH
  change (∫⁻ x,f x ∂(((A:Measure U[k,l]).prod ρ).prod ν).map H)=_
  rw [lintegral_map hf hH]
  change (∫⁻ x,g x ∂((A:Measure U[k,l]).prod ρ).prod ν)=_
  rw [lintegral_prod _ hg.aemeasurable]
  rw [lintegral_prod _ hg.lintegral_prod_right'.aemeasurable]
  rfl

set_option maxHeartbeats 7500000 in
theorem exists_lintegral_pow_crossoverQuadraticArrayProposal_le
    {δ H : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C : ℝ≥0∞,C≠⊤ ∧ ∀ {l : ℕ} {q W : ℝ},0≤q → q≤1-δ → 0<W → (l+1:ℝ)/W≤H →
      ∀ (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤),
      let A := crossoverQuadraticFrameArrayMeasure k l q W h
      (∫⁻ x : X[k+2]×ℝ,(ENNReal.ofReal x.2)^p
        ∂(crossoverQuadraticArrayProposal k l q W h:Measure (X[k+2]×ℝ)))≤(A.mass:ℝ≥0∞)⁻¹*C := by
  obtain ⟨C,hC,hRet⟩ := exists_lintegral_pow_crossoverQuadraticFrameReturn_le (H:=H) hδ hδ' (k+1) p
  refine ⟨C,hC,?_⟩
  intro l q W hq hBulk hW hRatio h A
  let K := ginibreCyclicComplexRowCovariance l q W
  let E := ginibreFrameQuadraticReadoutEquiv (k+1) l
  let ρ := quadraticRingGaussianIncrementLaw q W l
  let σ := ginibreScalarTangentFreeLaw l q W
  let f (x : (Fin l→HermitianMatrixCoordinates (k+1))×(Fin l→ℝ)) :=
    (ENNReal.ofReal (ginibreRowConstraintDensityRatio K (ginibreFrameClosingRowWeight x.2 x.1)))^p
  have hf : Measurable f :=
    (((measurable_ginibreFrameConstraintDensityRatio K).comp measurable_swap).ennreal_ofReal).pow_const p
  have he := measurePreserving_ginibreFrameQuadraticReadoutEquiv (k:=k) (l:=l) hq hδ hδ' hBulk hW
  have hE : Measurable E := E.measurable
  have hApply (x : Fin l→HermitianMatrixCoordinates (k+1)) : Measurable (fun a ↦ f (x,a)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hMeas : Measurable (fun x ↦ ∫⁻ a,f (x,a) ∂σ) := hf.lintegral_prod_right'
  rw [lintegral_crossoverQuadraticArrayProposal k l hq hδ hδ' hBulk hW h _
    (measurable_snd.ennreal_ofReal.pow_const p)]
  simp_rw [show ∀ u b z, (ENNReal.ofReal ((crossoverQuadraticFrameRankMap (k+1) l q W u b z).2))^p=
    f (E u,ringFreeIncrements b) from fun _ _ _ ↦ rfl,lintegral_const,measure_univ,mul_one]
  change (∫⁻ u,∫⁻ b,f (E u,ringFreeIncrements b) ∂ρ ∂(A.normalize:Measure U[k,l]))≤_
  have hB (u : U[k,l]) : (∫⁻ b,f (E u,ringFreeIncrements b) ∂ρ)=∫⁻ a,f (E u,a) ∂σ :=
    (lintegral_map (hApply (E u)) continuous_ringFreeIncrements.measurable).symm
  simp_rw [hB]
  rw [A.toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W h),
    lintegral_smul_measure]
  have hA₀ : A.mass≠0 := (FiniteMeasure.mass_nonzero_iff A).mpr (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W h)
  change (↑(A.mass⁻¹):ℝ≥0∞)*(∫⁻ u,∫⁻ a,f (E u,a) ∂σ ∂(A:Measure U[k,l]))≤_
  rw [ENNReal.coe_inv hA₀]
  apply mul_le_mul' le_rfl
  let F (x : Fin l→HermitianMatrixCoordinates (k+1)) := ∫⁻ a,f (x,a) ∂σ
  let μ := (A:Measure U[k,l]).map E
  have hMap : (∫⁻ u,F (E u) ∂(A:Measure U[k,l]))=∫⁻ x,F x ∂μ :=
    (lintegral_map (μ:=(A:Measure U[k,l])) hMeas hE).symm
  have hProd : (∫⁻ x,F x ∂μ)=∫⁻ p,f p ∂μ.prod σ :=
    (lintegral_prod _ hf.aemeasurable).symm
  have hHier : (∫⁻ p,f p ∂μ.prod σ)≤C := by
    unfold μ
    rw [show (A:Measure U[k,l]).map E=_ from he.map_eq]
    exact hRet hq hBulk hW hRatio
  exact hMap.trans_le (hProd.trans_le hHier)

theorem ae_crossoverQuadraticArrayProposal_nonneg
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    ∀ᵐ x : X[k+2]×ℝ ∂(crossoverQuadraticArrayProposal k l q W h:Measure (X[k+2]×ℝ)),0≤x.2 := by
  let P := (((crossoverQuadraticFrameArrayMeasure k l q W h).normalize.prod
    (crossoverQuadraticDiagonalLaw l q W)).prod (crossoverQuadraticDriverLaw (k+1) l q W))
  let T := crossoverQuadraticArrayRankMap k l q W
  have hT := measurable_crossoverQuadraticArrayRankMap k l hq hδ hδ' hBulk hW
  change ∀ᵐ x : X[k+2]×ℝ ∂(P:Measure P[k,l]).map T,0≤x.2
  rw [ae_map_iff hT.aemeasurable (measurableSet_le measurable_const measurable_snd)]
  exact ae_of_all _ fun x ↦ ginibreRowConstraintDensityRatio_nonneg_frozen _
    (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW l).1
    (ringFreeIncrements x.1.2) (ginibreFrameQuadraticReadoutEquiv (k+1) l x.1.1)

end NHBandPoisson
