module

public import NHBandPoisson.CrossoverSourceCompactMaskedCyclic
public import NHBandPoisson.CompactRandomTestConvergence

/-! Centered deterministic subset sums of compact finite-range
scores converge to zero at the crossover scaling. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem tendsto_integral_sq_crossoverSourceCompactMasked_centered_zero
    (k N : ℕ) (l : ℕ→ℕ) (t a : ℕ→ℝ) (ht : ∀ n,0<t n)
    {T : ℝ} (hT : 0<T) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*(a n)^2) atTop (𝓝 0))
    (A : ∀ n, Fin (l n + 1) → Bool) (F : ℕ→(Fin (N+1)→G[k])→ℝ) (hF : ∀ n,Measurable (F n)) {B : ℝ} :
    let P n := Measure.pi (fun _ : Fin (N+1) ↦ H[k].withDensity (ginibreSpectralHeatKernel k (t n)))
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let Y n (x : Fin (l n+1)→G[k]) := if h : N+1≤l n+1 then
      a n * ∑ i, (if A n i = true then
        crossoverCyclicBlockScore h (F n) x i - ∫ z, F n z ∂P n else 0)
      else 0
    (∀ᶠ n in atTop,MemLp (F n) 2 (P n) ∧ variance (F n) (P n)≤B) →
    (∀ᶠ n in atTop,MemLp (Y n) 2 (ν n)) ∧
    Tendsto (fun n ↦ ∫ x,(Y n x)^2 ∂ν n) atTop (𝓝 0) := by
  intro P ν Y hMoment
  have hMin : 0<T/2 := half_pos hT
  have hMax : T<2*T := by linarith only [hT]
  have hRange : ∀ᶠ n in atTop,T/2≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤2*T := by
    filter_upwards [hTime.eventually (Ioi_mem_nhds (half_lt_self hT)),hTime.eventually_lt_const hMax] with n h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  obtain ⟨D,hD,hBound⟩ := exists_memLp_and_integral_sq_crossoverSourceCompactMaskedCyclic_le k
    hMin ((half_lt_self hT).le.trans hMax.le)
  have hNear : ∀ᶠ n in atTop,MemLp (Y n) 2 (ν n) ∧
      (∫ x,(Y n x)^2 ∂ν n)≤(D*((2:ℝ)^N*B))*((l n+1:ℝ)*(a n)^2) := by
    filter_upwards [hl.eventually_ge_atTop (6*N+3),hMoment,hRange] with n hln hn htn
    have hLarge : 6*N+3≤l n+1 := by omega
    have hN : N+1≤l n+1 := by omega
    let m := ∫ z,F n z ∂P n
    let Z (x : Fin (l n+1)→G[k]) := ∑ i, if A n i = true then
      crossoverCyclicBlockScore hN (F n) x i - m else 0
    obtain ⟨hLp,hL2⟩ := hBound (ht n) (l n) N hLarge htn.1 htn.2 (A n) (F n) (hF n) hn.1
    have hZ : MemLp Z 2 (ν n) := hLp
    have hEq : Y n = fun x ↦ a n*Z x := by
      funext x
      simp only [Y,dite_eq_left hN,Z,m]
    rw [hEq]
    refine ⟨hZ.const_mul _,?_⟩
    simp only [mul_pow,integral_const_mul]
    calc
      _ ≤ (a n)^2*(D*(l n+1:ℝ)*((2:ℝ)^N*variance (F n) (P n))) :=
        mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
      _ ≤ (a n)^2*(D*(l n+1:ℝ)*((2:ℝ)^N*B)) := by gcongr; exact hn.2
      _ = _ := by ring
  refine ⟨hNear.mono fun _ h ↦ h.1,?_⟩
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (hNear.mono fun _ h ↦ h.2) ?_
  simpa only [mul_zero] using hScale.const_mul (D*((2:ℝ)^N*B))

theorem tendsto_measureReal_abs_crossoverSourceCompactMasked_centered_gt
    (k N : ℕ) (l : ℕ→ℕ) (t a : ℕ→ℝ) (ht : ∀ n,0<t n)
    {T : ℝ} (hT : 0<T) (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*(a n)^2) atTop (𝓝 0))
    (A : ∀ n, Fin (l n + 1) → Bool) (F : ℕ→(Fin (N+1)→G[k])→ℝ) (hF : ∀ n,Measurable (F n)) {B : ℝ} :
    let P n := Measure.pi (fun _ : Fin (N+1) ↦ H[k].withDensity (ginibreSpectralHeatKernel k (t n)))
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let Y n (x : Fin (l n+1)→G[k]) := if h : N+1≤l n+1 then
      a n * ∑ i, (if A n i = true then
        crossoverCyclicBlockScore h (F n) x i - ∫ z, F n z ∂P n else 0)
      else 0
    (∀ᶠ n in atTop,MemLp (F n) 2 (P n) ∧ variance (F n) (P n)≤B) →
    ∀ ε>0,Tendsto (fun n ↦ (ν n).real {x | ε < |Y n x|}) atTop (𝓝 0) := by
  intro P ν Y hMoment ε hε
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (l n)
  obtain ⟨hLp,h⟩ := tendsto_integral_sq_crossoverSourceCompactMasked_centered_zero k N l t a ht hT hTime hl
    hScale A F hF hMoment
  exact tendsto_measureReal_abs_gt_of_tendsto_integral_sq ν Y
    (hLp.mono fun _ hn ↦ (memLp_two_iff_integrable_sq hn.aestronglyMeasurable).mp hn) h hε

end NHBandPoisson
