module

public import NHBandPoisson.CrossoverCompactBridgeCenteredSum

/-! One-step corrections of order the step duration concentrate on a
compact heat bridge around the sum of their independent one-step means. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem tendsto_integral_sq_crossoverCompactBridge_additive_centered_zero
    (k : ℕ) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {T : ℝ} (hT : 0<T) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hl : ∀ᶠ n in atTop,1≤l n)
    (f : ℕ→G[k]→ℝ) (hf : ∀ n,Measurable (f n)) {A : ℝ} (hA : 0≤A) :
    let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let F n (x : Fin (l n+1)→G[k]) := (∑ i,f n (x i))-(l n+1:ℝ)*(∫ u,f n u ∂η n)
    (∀ᶠ n in atTop,MemLp (f n) 2 (η n) ∧ (∫ u,(f n u)^2 ∂η n)≤A*(t n)^2) →
    (∀ᶠ n in atTop,MemLp (F n) 2 (ν n)) ∧
      Tendsto (fun n ↦ ∫ x,(F n x)^2 ∂ν n) atTop (𝓝 0) := by
  intro η ν F hMoment
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
  have hMin : 0<T/2 := half_pos hT
  have hMax : T<2*T := by linarith only [hT]
  have hRange : ∀ᶠ n in atTop,T/2≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤2*T := by
    filter_upwards [hTime.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime.eventually_lt_const hMax] with n h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  obtain ⟨D,hD,hBound⟩ := exists_memLp_and_integral_sq_crossoverCompactBridgeCenteredSum_le k
    hMin ((half_lt_self hT).le.trans hMax.le)
  have hNear : ∀ᶠ n in atTop,MemLp (F n) 2 (ν n) ∧
      (∫ x,(F n x)^2 ∂ν n)≤D*(2*T)*A*t n := by
    filter_upwards [hl,hMoment,hRange] with n hln hn htn
    let m := ∫ u,f n u ∂η n
    let g (u : G[k]) := f n u-m
    have hg : Measurable g := (hf n).sub measurable_const
    have hG : MemLp g 2 (η n) := hn.1.sub (memLp_const m)
    have hC : (∫ u,g u ∂η n)=0 := by
      have hi := hn.1.integrable (by norm_num : (1:ℝ≥0∞)≤2)
      have he := integral_sub hi (integrable_const m)
      change (∫ u,g u ∂η n)=_
      rw [he,integral_const,probReal_univ,one_smul]
      exact sub_self m
    have hVar : (∫ u,(g u)^2 ∂η n)≤A*(t n)^2 := by
      rw [← variance_eq_integral (hf n).aemeasurable]
      exact (variance_le_expectation_sq hn.1.aestronglyMeasurable).trans hn.2
    have he : F n = fun x ↦ ∑ i,g (x i) := by
      funext x
      simp only [F,g,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rfl
    obtain ⟨hLp,hL2⟩ := hBound (ht n) (l n) hln htn.1 htn.2 g hg hG hC
    rw [he]
    refine ⟨hLp,hL2.trans ?_⟩
    calc
      _ ≤ D*(l n+1:ℝ)*(A*(t n)^2) :=
        mul_le_mul_of_nonneg_left hVar (by positivity)
      _ = (D*A*t n)*((l n+1:ℝ)*t n) := by ring
      _ ≤ (D*A*t n)*(2*T) := mul_le_mul_of_nonneg_left htn.2 (mul_nonneg (mul_nonneg hD.le hA) (ht n).le)
      _ = _ := by ring
  refine ⟨hNear.mono fun _ h ↦ h.1,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (hNear.mono fun _ h ↦ h.2) ?_
  simpa only [mul_zero] using ht₀.const_mul (D*(2*T)*A)

end NHBandPoisson
