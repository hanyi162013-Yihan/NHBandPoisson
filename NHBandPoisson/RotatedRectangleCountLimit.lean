module

public import NHBandPoisson.SingleCutRectangleLimit
public import NHBandPoisson.SpectralRotation

/-! Rotating the entire coupled matrix law extends the rectangle count
comparison to rectangles with arbitrary orientation. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace NHBandPoisson

theorem eigenvalueCountIn_smul_of_ne_zero {W L : ℕ} (A : BandMatrix W L) (S : Set ℂ)
    {c : ℂ} (hc : c≠0) :
    (eigenvalueCountIn (c • A) S:ℝ)=eigenvalueCountIn A ((fun w : ℂ ↦ w*c) ⁻¹' S) := by
  let f : ℂ → ℝ := S.indicator (fun _ ↦ 1)
  rw [eigenvalueCountIn_cast_eq_sum,eigenvalueCountIn_cast_eq_sum]
  change (∑ j,f (orderedEigenvalues (c • A) j))=_
  rw [sum_orderedEigenvalues_eq_sum_roots,roots_charpoly_smul_of_ne_zero A hc,Multiset.map_map,
    ← sum_orderedEigenvalues_eq_sum_roots]
  rfl

theorem cutPeriodicWrap_smul {W L : ℕ} (A : BandMatrix W L) (c : ℂ) :
    cutPeriodicWrap (c • A)=c • cutPeriodicWrap A := by
  ext i j
  by_cases h : OpenAdjacent i.1 j.1 <;> simp [cutPeriodicWrap,h]

theorem ringOpenCountGap_preimage_mul_unit (W L : ℕ) {S : Set ℂ} (hS : MeasurableSet S)
    (c : ℂ) (hc : ‖c‖₊=1) :
    ringOpenCountGap W L ((fun w : ℂ ↦ w*c) ⁻¹' S)=ringOpenCountGap W L S := by
  have hc₀ : c≠0 := by intro h; simp [h] at hc
  let T (A : BandMatrix W L) := c • A
  have hT : Measurable T :=
    ((continuous_const : Continuous (fun _ : BandMatrix W L ↦ c)).smul continuous_id).measurable
  let g (A : BandMatrix W L) :=
    |(eigenvalueCountIn A S:ℝ)-(eigenvalueCountIn (cutPeriodicWrap A) S:ℝ)|
  have hg : Measurable g := continuous_abs.measurable.comp
    ((measurable_eigenvalueCountIn_real hS).sub ((measurable_eigenvalueCountIn_real hS).comp
      (continuous_cutPeriodicWrap W L).measurable))
  have hEq (A : BandMatrix W L) : g (T A)=
      |(eigenvalueCountIn A ((fun w : ℂ ↦ w*c) ⁻¹' S):ℝ)-
        (eigenvalueCountIn (cutPeriodicWrap A) ((fun w : ℂ ↦ w*c) ⁻¹' S):ℝ)| := by
    unfold T g
    rw [cutPeriodicWrap_smul,eigenvalueCountIn_smul_of_ne_zero A S hc₀,
      eigenvalueCountIn_smul_of_ne_zero (cutPeriodicWrap A) S hc₀]
  unfold ringOpenCountGap
  simp_rw [← hEq]
  change (∫ A,g (T A) ∂matrixLaw W L)=∫ A,g A ∂matrixLaw W L
  calc
    _=∫ A,g A ∂(matrixLaw W L).map T :=
      (integral_map hT.aemeasurable hg.aestronglyMeasurable).symm
    _=_ := by rw [show (matrixLaw W L).map T=matrixLaw W L from matrixLaw_map_smul_unit W L c hc]

/-- Proposition 5.3 for rectangles whose orientations may depend on the size. -/
theorem tendsto_ringOpenCountGap_rotatedRectangles {δ U P : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hU : 0≤U) (hP : 0≤P)
    (W L : ℕ → ℕ) (a b c d : ℕ → ℝ) (q : ℕ → ℂ) (hq : ∀ n,‖q n‖₊=1)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : SingleCutBandwidthScale W L)
    (hab : ∀ n,a n<b n) (hcd : ∀ n,c n<d n)
    (hS : ∀ n,((fun w : ℂ ↦ w*q n) ⁻¹' planarRectangle (a n) (b n) (c n) (d n))⊆bulk δ)
    (hArea : ∀ᶠ n in atTop, (b n-a n)*(d n-c n)≤U/((W n*L n:ℕ):ℝ))
    (hPerim : ∀ᶠ n in atTop, (b n-a n)+(d n-c n)≤P) :
    Tendsto (fun n ↦ ringOpenCountGap (W n) (L n)
      ((fun w : ℂ ↦ w*q n) ⁻¹' planarRectangle (a n) (b n) (c n) (d n))) atTop (𝓝 0) := by
  simp_rw [fun n ↦ ringOpenCountGap_preimage_mul_unit (W n) (L n)
    (measurableSet_planarRectangle (a n) (b n) (c n) (d n)) (q n) (hq n)]
  apply tendsto_ringOpenCountGap_rectangles hδ hδ' hU hP W L a b c d
    hW hL hN hScale hab hcd _ hArea hPerim
  intro n z hz
  have hq₀ : q n≠0 := by intro h; simpa [h] using hq n
  have hq₁ : ‖q n‖=1 := congrArg ((↑) : ℝ≥0 → ℝ) (hq n)
  have hMem : z*(q n)⁻¹∈(fun w : ℂ ↦ w*q n) ⁻¹' planarRectangle (a n) (b n) (c n) (d n) := by
    change (z*(q n)⁻¹)*q n∈planarRectangle (a n) (b n) (c n) (d n)
    rwa [mul_assoc,inv_mul_cancel₀ hq₀,mul_one]
  have he : ‖z*(q n)⁻¹‖=‖z‖ := by rw [norm_mul,norm_inv,hq₁,inv_one,mul_one]
  have h := hS n hMem
  change ‖z*(q n)⁻¹‖^2≤1-δ at h
  rwa [he] at h

end NHBandPoisson
