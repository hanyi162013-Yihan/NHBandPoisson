module

public import NHBandPoisson.CrossoverCompactCubicTruncatedPhase
public import NHBandPoisson.CrossoverCompactCubicPrefixError
public import NHBandPoisson.CharacteristicFunctionL2Comparison

/-! The difference between the full compact phase and the phase
computed on a prefix is controlled by the omitted window, the short
prefix boundary, and two geometric tails. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

private theorem integral_abs_le_of_eLpNorm_two_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω→ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0≤B) (hNorm : eLpNorm f 2 μ≤ENNReal.ofReal B) :
    (∫ x,|f x| ∂μ)≤B := by
  have hSq := (ginibreMemLp_two_and_integral_sq_le hf.aestronglyMeasurable hB hNorm).2
  exact (integral_abs_le_sqrt_integral_sq hf).trans ((Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq hB))

set_option maxHeartbeats 24000000 in
theorem integral_abs_crossoverCompactCubicPhase_sub_prefix_le
    {L m k : ℕ} [NeZero L] [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : ℕ} (hm : m<L) (hN : 2*N≤m)
    (z : Fin L→Ω→Matrix (Fin k) (Fin k) ℂ) (hz : ∀ i,MemLp (z i) 6 μ)
    {W q v r : ℝ} (hW : 0≤W) (hv : 0≤v) (hNorm : ∀ i,eLpNorm (z i) 6 μ≤ENNReal.ofReal v)
    (D : ℝ) :
    let len := L-m+2*N
    let start : Fin L := ⟨m-N,by omega⟩
    let e := ginibreCyclicWindowIndex (show len≤L by omega) start
    let b := 1-ginibreAngularIncrementWeight q
    let a := -ginibreAngularIncrementWeight q/b
    let B := 192*(k:ℝ)*(v/(1-r))^3
    let K := (3*(2/(1-r))^3+(b⁻¹)^3)/54
    let A (x : Ω) := ∑ i∈Finset.univ.filter (fun i : Fin len ↦ N≤ i.val),
      ginibreCyclicAngularCubic a N (fun j ↦ z j x) (e i)
    let F (x : Ω) := crossoverCompactLinearCubicPhase q W (fun j ↦ z j x)
    let P (x : Ω) := crossoverCompactLinearCubicPhase q W (fun j : Fin m ↦ z (Fin.castLE hm.le j) x)
    1/2≤b → |a|≤r → r<1 → MemLp A 2 μ → (∫ x,(A x)^2 ∂μ)≤D →
      (∫ x,|F x-P x| ∂μ)≤
        2*(W*(L:ℝ)*B*K*r^N)+(W*((b⁻¹)^3/54))*Real.sqrt (2*(D+((N:ℝ)*B)^2)) := by
  intro len start e b a B K A F P hb ha hr hA hA₂
  let c := W*((b⁻¹)^3/54)
  let U (x : Ω) := crossoverCompactTruncatedCubicPhase q W N (fun j ↦ z j x)
  let V (x : Ω) := crossoverCompactTruncatedCubicPhase q W N (fun j : Fin m ↦ z (Fin.castLE hm.le j) x)
  let E := W*(L:ℝ)*B*K*r^N
  have hb₀ : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le hb
  have hc : 0≤c := by unfold c; positivity
  have hr₀ : 0≤r := (abs_nonneg _).trans ha
  have hB : 0≤B := by unfold B; positivity
  have hK : 0≤K := by unfold K; positivity
  have hE : 0≤E := by unfold E; positivity
  have hEₘ : 0≤W*(m:ℝ)*B*K*r^N := by positivity
  have hFull := memLp_and_eLpNorm_crossoverCompactCubicTruncatedPhase_error_le (μ:=μ)
    (show 0<L by omega) z hz (q:=q) hW hv hNorm (show N≤L by omega) hb ha hr
  have hPrefix := memLp_and_eLpNorm_crossoverCompactCubicTruncatedPhase_error_le (μ:=μ)
    (Nat.pos_of_ne_zero (NeZero.ne m)) (fun i : Fin m ↦ z (Fin.castLE hm.le i)) (fun _ ↦ hz _) (q:=q)
    hW hv (fun _ ↦ hNorm _) (show N≤m by omega) hb ha hr
  have hF : MemLp (F-U) 2 μ := hFull.1
  have hP : MemLp (P-V) 2 μ := hPrefix.1
  have hFL : (∫ x,|F x-U x| ∂μ)≤E :=
    integral_abs_le_of_eLpNorm_two_le hF hE hFull.2
  have hPL : (∫ x,|P x-V x| ∂μ)≤E := by
    refine (integral_abs_le_of_eLpNorm_two_le hP hEₘ hPrefix.2).trans ?_
    unfold E
    gcongr
  let T (x : Ω) :=
    (∑ i : Fin L,ginibreCyclicAngularCubic a N (fun j ↦ z j x) i)-
      (∑ i : Fin m,ginibreCyclicAngularCubic a N (fun j ↦ z (Fin.castLE hm.le j) x) i)
  have hT := memLp_and_integral_sq_crossoverCompactCubicPrefix_error_le hm hN z hz hv hNorm ha hr D hA hA₂
  have hTU : U-V=c • T := by
    funext x
    change c*(∑ i : Fin L,ginibreCyclicAngularCubic a N (fun j ↦ z j x) i)-
      c*(∑ i : Fin m,ginibreCyclicAngularCubic a N (fun j ↦ z (Fin.castLE hm.le j) x) i)=c*T x
    rw [← mul_sub]
  have hUV : MemLp (U-V) 2 μ := hTU ▸ hT.1.const_smul c
  have hUVL : (∫ x,|U x-V x| ∂μ)≤c*Real.sqrt (2*(D+((N:ℝ)*B)^2)) := by
    have hAbs (x : Ω) : |U x-V x|=c*|T x| := by
      have h := congrFun hTU x
      change U x-V x=c*T x at h
      rw [h,abs_mul,abs_of_nonneg hc]
    simp_rw [hAbs]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_abs_le_sqrt_integral_sq hT.1).trans (Real.sqrt_le_sqrt hT.2)) hc
  have hFP : MemLp (F-P) 2 μ := by
    have he : F-P=(F-U)+(U-V)-(P-V) := by abel
    rw [he]
    exact (hF.add hUV).sub hP
  have hInt {X : Ω→ℝ} (hX : MemLp X 2 μ) : Integrable (fun x ↦ |X x|) μ := by
    simpa only [Real.norm_eq_abs] using (hX.integrable (by norm_num)).norm
  have hI₁ : Integrable (fun x ↦ |F x-U x|) μ := hInt hF
  have hI₂ : Integrable (fun x ↦ |U x-V x|) μ := hInt hUV
  have hI₃ : Integrable (fun x ↦ |P x-V x|) μ := hInt hP
  calc
    _ ≤ ∫ x,|F x-U x|+|U x-V x|+|P x-V x| ∂μ := by
      exact integral_mono (hInt hFP) (((hInt hF).add (hInt hUV)).add (hInt hP)) (fun x ↦ by
        rw [show F x-P x=(F x-U x+(U x-V x))+(V x-P x) by ring]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _)) (by rw [abs_sub_comm])))
    _ = (∫ x,|F x-U x| ∂μ)+(∫ x,|U x-V x| ∂μ)+(∫ x,|P x-V x| ∂μ) := by
      have hSum := integral_add (hI₁.add hI₂) hI₃
      simp only [Pi.add_apply] at hSum
      rw [hSum,integral_add hI₁ hI₂]
    _ ≤ E+c*Real.sqrt (2*(D+((N:ℝ)*B)^2))+E :=
      add_le_add (add_le_add hFL hUVL) hPL
    _ = _ := by ring

end NHBandPoisson
