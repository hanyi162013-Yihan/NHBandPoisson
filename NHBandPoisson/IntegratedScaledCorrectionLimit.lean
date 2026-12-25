module

public import NHBandPoisson.IntegrableTranslationBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Monoid

/-! An integrated correction with converging coefficients and
integrable profile functions gives a scaled L¹ limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace NHBandPoisson

private theorem integral_abs_finsetSum_le {ι : Type*} (s : Finset ι) (G : ι → ℝ → ℝ)
    (hG : ∀ i ∈ s, Integrable (G i)) :
    (∫ x, |∑ i ∈ s, G i x|) ≤ ∑ i ∈ s, ∫ x, |G i x| := by
  have hI := integrable_finsetSum s hG
  have hA := integrable_finsetSum s (fun i hi ↦ (hG i hi).abs)
  calc
    _ ≤ ∫ x, ∑ i ∈ s, |G i x| := integral_mono hI.abs hA fun x ↦
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := integral_finsetSum s fun i hi ↦ (hG i hi).abs

set_option maxHeartbeats 2500000 in
theorem tendsto_integral_abs_scaled_of_integrable_correction
    {ι : Type*} [Fintype ι] (p : ℕ) {F : ℕ → ℝ → ℝ}
    {D : ι → ℝ → ℝ} (hD : ∀ i, Integrable (D i))
    {c : ℕ → ι → ℝ} {b : ι → ℝ} {ε R : ℕ → ℝ}
    (hc : ∀ i, Tendsto (fun N : ℕ ↦ (N:ℝ)^p*c N i) atTop (𝓝 (b i)))
    (hε : Tendsto ε atTop (𝓝 0)) (hR : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*R N) atTop (𝓝 0))
    (hApprox : ∀ᶠ N : ℕ in atTop, ∃ DN : ι → ℝ → ℝ,
      (∀ i, Integrable (DN i) ∧ (∫ x, |DN i x-D i x|) ≤ ε N) ∧
      Integrable (fun x ↦ F N x-∑ i, c N i*DN i x) ∧
      (∫ x, |F N x-∑ i, c N i*DN i x|) ≤ R N) :
    Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^p*F N x-∑ i, b i*D i x|) atTop (𝓝 0) := by
  let A (N : ℕ) (i : ι) := (N:ℝ)^p*c N i
  let C (N : ℕ) (i : ι) := |A N i-b i| *(∫ x, |D i x|)+|A N i| * ε N
  let E (N : ℕ) := (N:ℝ)^p*R N+∑ i, C N i
  have hC (i : ι) : Tendsto (fun N ↦ C N i) atTop (𝓝 0) := by
    have h₁ := ((hc i).sub_const (b i)).abs.mul_const (∫ x, |D i x|)
    have h₂ := (hc i).abs.mul hε
    simpa only [C,A,sub_self,abs_zero,zero_mul,mul_zero,add_zero] using h₁.add h₂
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ ↦ hC i)
    simpa only [E,Finset.sum_const_zero,add_zero] using hR.add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hApprox] with N hN
  obtain ⟨DN,hDN,hF,hB⟩ := hN
  let G (x : ℝ) := (N:ℝ)^p*(F N x-∑ i, c N i*DN i x)
  let V (i : ι) (x : ℝ) := (A N i-b i)*D i x+ A N i*(DN i x-D i x)
  have hG : Integrable G := hF.const_mul _
  have hV (i : ι) : Integrable (V i) :=
    ((hD i).const_mul _).add (((hDN i).1.sub (hD i)).const_mul _)
  have hS := integrable_finsetSum Finset.univ fun i _ ↦ hV i
  have he (x : ℝ) : (N:ℝ)^p*F N x-∑ i, b i*D i x = G x+∑ i, V i x := by
    unfold G V A
    have he' (i : ι) :
        ((N:ℝ)^p*c N i-b i)*D i x+(N:ℝ)^p*c N i*(DN i x-D i x) =
          (N:ℝ)^p*(c N i*DN i x)-b i*D i x := by ring
    simp_rw [he']
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hVB (i : ι) : (∫ x, |V i x|) ≤ C N i := by
    let U (x : ℝ) := (A N i-b i)*D i x
    let W (x : ℝ) := A N i*(DN i x-D i x)
    have hU : Integrable U := (hD i).const_mul _
    have hW : Integrable W := ((hDN i).1.sub (hD i)).const_mul _
    change (∫ x, |U x+W x|) ≤ _
    calc
      _ ≤ ∫ x, |U x|+|W x| := integral_mono (hU.add hW).abs (hU.abs.add hW.abs) fun _ ↦ abs_add_le _ _
      _ = |A N i-b i| *(∫ x, |D i x|)+|A N i| *(∫ x, |DN i x-D i x|) := by
        rw [integral_add hU.abs hW.abs]
        simp_rw [U,W,abs_mul,integral_const_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDN i).2 (abs_nonneg _))
  simp_rw [he]
  calc
    _ ≤ ∫ x, |G x|+|∑ i, V i x| := integral_mono (hG.add hS).abs (hG.abs.add hS.abs)
      fun _ ↦ abs_add_le _ _
    _ = (∫ x, |G x|)+(∫ x, |∑ i, V i x|) := integral_add hG.abs hS.abs
    _ ≤ (N:ℝ)^p*R N+∑ i, C N i := by
      apply add_le_add
      · simp_rw [G,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^p),integral_const_mul]
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      · exact (integral_abs_finsetSum_le Finset.univ V fun i _ ↦ hV i).trans
          (Finset.sum_le_sum fun i _ ↦ hVB i)
    _ = _ := rfl

end NHBandPoisson
