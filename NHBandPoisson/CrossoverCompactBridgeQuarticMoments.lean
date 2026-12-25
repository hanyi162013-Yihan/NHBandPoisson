module

public import NHBandPoisson.CrossoverCompactBridgeProperWindow

/-! Splitting the compact bridge into two proper windows gives
fixed exponential moments for the clipped quartic correction. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 4200000 in
theorem exists_crossoverCompactBridge_sum_error_le (k : ℕ)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hTimes : TMin≤TMax) :
    ∃ D>0, ∀ (τ : ℝ), 0<τ → ∀ n : ℕ, 1≤n →
      TMin≤(n+1:ℝ)*τ → (n+1:ℝ)*τ≤TMax →
      ∀ (v : G[k] → ℝ) (a : ℝ), Measurable v → (∀ u, 0≤v u) → 0≤a →
      (∫⁻ u, ENNReal.ofReal (Real.exp (2*v u)-1)
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k τ))≤ENNReal.ofReal a →
      (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i : Fin (n+1), v (x i))-1)
        ∂ginibreSpectralHeatBridge k τ n) ≤
        ENNReal.ofReal (D*a*(n+1:ℝ)*Real.exp (a*(n+1:ℝ))/2) := by
  obtain ⟨D,hD,hDom⟩ := exists_crossoverCompactBridge_window_bound k
    (a := TMin/3) (b := TMax) (by positivity) (by linarith only [hMin,hTimes])
  refine ⟨D,hD,fun τ hτ n hn hLow hHigh v a hv hv₀ ha hOne ↦ ?_⟩
  let η := (H[k]).withDensity (ginibreSpectralHeatKernel k τ)
  let ν := ginibreSpectralHeatBridge k τ n
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  let m := (n+1)/2
  let l := n+1-m
  have hm : m≤n+1 := by omega
  have hl : l≤n+1 := by omega
  have hml : m+l=n+1 := by omega
  have hm' : 3*m≤2*(n+1) := by omega
  have hl' : 3*l≤2*(n+1) := by omega
  let s : Fin (n+1) := ⟨m,by omega⟩
  let e := ginibreCyclicWindowIndex hm (0:Fin (n+1))
  let j := ginibreCyclicWindowIndex hl s
  let u (x : Fin (n+1) → G[k]) := x ∘ e
  let w (x : Fin (n+1) → G[k]) := x ∘ j
  have hWindow (d : ℕ) (hd : d≤n+1) (hd' : 3*d≤2*(n+1)) (s₀ : Fin (n+1))
      (f : (Fin d → G[k]) → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f (x ∘ ginibreCyclicWindowIndex hd s₀) ∂ν)≤
        ENNReal.ofReal D*∫⁻ z, f z ∂Measure.pi (fun _ : Fin d ↦ η) := by
    have hdN : d≤n := by omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hdN
    dsimp only [ν]
    subst n
    have hb' : ((d+b:ℕ)+1:ℝ)≤3*(b+1:ℝ) := by
      exact_mod_cast (show (d+b)+1≤3*(b+1) by omega)
    have hRest : TMin/3≤(b+1:ℝ)*τ := by
      have h := mul_le_mul_of_nonneg_right hb' hτ.le
      linarith only [h,hLow]
    exact hDom τ hτ d b hb' hRest hHigh s₀ f hf
  have hu : Measurable u := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (e i))
  have hw : Measurable w := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (j i))
  have h := lintegral_ginibreTwoDominatedWindows_le η ν v hv hv₀ ha hD.le hOne
    u w hu hw (hWindow m hm hm' 0) (hWindow l hl hl' s)
  have hSum (x : Fin (n+1) → G[k]) :
      (∑ i : Fin (n+1), v (x i))=(∑ i : Fin m, v (u x i))+(∑ i : Fin l, v (w x i)) := by
    let y (i : Fin (m+l)) := v (x (Fin.cast hml i))
    calc
      _ = ∑ i : Fin (m+l), y i := (Fintype.sum_equiv (finCongr hml)
        y (fun i : Fin (n+1) ↦ v (x i)) (fun _ ↦ rfl)).symm
      _ = _ := by
        rw [Fin.sum_univ_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro i _
          change v (x (Fin.cast hml (Fin.castAdd l i)))=v (x (e i))
          apply congrArg (fun q ↦ v (x q))
          apply Fin.ext
          simp [e,ginibreCyclicWindowIndex,finCycle_apply]
        · apply Finset.sum_congr rfl
          intro i _
          change v (x (Fin.cast hml (Fin.natAdd m i)))=v (x (j i))
          apply congrArg (fun q ↦ v (x q))
          have hLt : m+i.val<n+1 := by have := i.isLt; omega
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_natAdd,j,s,ginibreCyclicWindowIndex,
            finCycle_apply,Fin.val_add,Fin.val_castLE]
          rw [Nat.add_comm i.val m,Nat.mod_eq_of_lt hLt]
  simp_rw [hSum]
  have hCast : (m:ℝ)+l=(n+1:ℝ) := by exact_mod_cast hml
  rw [hCast] at h
  exact h

theorem exists_crossoverCompactBridge_quartic_le (k : ℕ) (hk : 0<k)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hTimes : TMin≤TMax)
    (B : ℝ) (hB : 0<B) :
    ∃ t₀ ε C : ℝ, 0<t₀ ∧ 0<ε ∧ 0<C ∧ ∀ (τ : ℝ), 0<τ → τ≤t₀ →
      ∀ n : ℕ, 1≤n → TMin≤(n+1:ℝ)*τ → (n+1:ℝ)*τ≤TMax →
      (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i : Fin (n+1),
        ginibreQuarticStepExponent τ⁻¹ B ε (x i))) ∂ginibreSpectralHeatBridge k τ n) ≤
        ENNReal.ofReal (1+C*((n+1:ℝ)*τ)) := by
  obtain ⟨T,ε,A,hT,hε,hA,hStep⟩ :=
    exists_ginibreHeatStepQuartic_integral_sub_one_le k hk (2*B) (by positivity)
  obtain ⟨D,hD,H⟩ := exists_crossoverCompactBridge_sum_error_le k hMin hTimes
  let C := D*A*Real.exp (A*TMax)/2
  refine ⟨T,ε,C,hT,hε,by unfold C; positivity,?_⟩
  intro τ hτ hτT n hn hLo hHi
  let ν := ginibreSpectralHeatBridge k τ n
  let v := ginibreQuarticStepExponent (k:=k) τ⁻¹ B ε
  have hV : Measurable v := measurable_ginibreQuarticStepExponent _ _ _
  have hV₀ (u : G[k]) : 0≤v u :=
    ginibreQuarticStepExponent_nonneg _ _ _ (inv_nonneg.mpr hτ.le) hB.le u
  have h2 (u : G[k]) : 2*v u = ginibreQuarticStepExponent τ⁻¹ (2*B) ε u := by
    unfold v ginibreQuarticStepExponent
    split_ifs <;> ring
  have hOne : (∫⁻ u, ENNReal.ofReal (Real.exp (2*v u)-1)
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k τ))≤ENNReal.ofReal (A*τ) := by
    simpa only [h2] using hStep τ hτ hτT
  let F (x : Fin (n+1) → G[k]) := ∑ i, v (x i)
  have hF (x : Fin (n+1) → G[k]) : 0≤F x :=
    Finset.sum_nonneg (fun i _ ↦ hV₀ (x i))
  have hFM : Measurable F := Finset.measurable_sum _ (fun i _ ↦ hV.comp (measurable_pi_apply i))
  have hError : (∫⁻ x,ENNReal.ofReal (Real.exp (F x)-1) ∂ν)≤
      ENNReal.ofReal (C*((n+1:ℝ)*τ)) := by
    refine (H τ hτ n hn hLo hHi v (A*τ) hV hV₀ (by positivity) hOne).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hExp : Real.exp (A*τ*(n+1:ℝ))≤Real.exp (A*TMax) := by
      apply Real.exp_le_exp.mpr
      rw [mul_right_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left hHi hA.le
    calc
      _ ≤ D*(A*τ)*(n+1:ℝ)*Real.exp (A*TMax)/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (by norm_num)
      _ = C*((n+1:ℝ)*τ) := by unfold C; ring
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ n
  have hRead (x : Fin (n+1) → G[k]) : ENNReal.ofReal (Real.exp (F x)) =
      ENNReal.ofReal (Real.exp (F x)-1)+1 := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (sub_nonneg.mpr (Real.one_le_exp (hF x))) zero_le_one,
      sub_add_cancel]
  have hMeas : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (F x)-1)) :=
    (hFM.exp.sub measurable_const).ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂ν)≤_
  simp_rw [hRead]
  rw [lintegral_add_left hMeas,lintegral_const,measure_univ,mul_one]
  calc
    _ ≤ ENNReal.ofReal (C*((n+1:ℝ)*τ))+1 := add_le_add hError le_rfl
    _ = _ := by rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add
      (by unfold C; positivity) zero_le_one,add_comm]

end NHBandPoisson
