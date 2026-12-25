module

public import NHBandPoisson.GinibreHeatQuarticStep
public import NHBandPoisson.GinibreBridgeWindowErrors

/-! Two complementary cyclic windows transfer the independent
quartic exponential estimate to the entire closed heat bridge. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem exists_ginibreSpectralHeatBridge_sum_error_le (k : ℕ) :
    ∃ T D : ℝ, 0<T ∧ 0<D ∧ ∀ (τ : ℝ), 0<τ → ∀ n : ℕ, 1≤n →
      (n+1:ℝ)*τ≤T →
      ∀ (v : U[k] → ℝ) (a : ℝ), Measurable v → (∀ u, 0≤v u) → 0≤a →
      (∫⁻ u, ENNReal.ofReal (Real.exp (2*v u)-1)
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k τ))≤ENNReal.ofReal a →
      (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i : Fin (n+1), v (x i))-1)
        ∂ginibreSpectralHeatBridge k τ n) ≤
        ENNReal.ofReal (D*a*(n+1:ℝ)*Real.exp (a*(n+1:ℝ))/2) := by
  obtain ⟨T,D,hT,hD,hDom⟩ := exists_ginibreSpectralHeatBridge_window_bound k
  refine ⟨T,D,hT,hD,fun τ hτ n hn hSmall v a hv hv₀ ha hOne ↦ ?_⟩
  let η := (H[k]).withDensity (ginibreSpectralHeatKernel k τ)
  let ν := ginibreSpectralHeatBridge k τ n
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  let m := (n+1)/2
  let l := n+1-m
  have hm : m≤n+1 := by omega
  have hl : l≤n+1 := by omega
  have hm₀ : 0<m := by omega
  have hml : m+l=n+1 := by omega
  have hm' : 3*m≤2*(n+1) := by omega
  have hl' : 3*l≤2*(n+1) := by omega
  let s : Fin (n+1) := ⟨m,by omega⟩
  let e := ginibreCyclicWindowIndex hm (0:Fin (n+1))
  let j := ginibreCyclicWindowIndex hl s
  let u (x : Fin (n+1) → U[k]) := x ∘ e
  let w (x : Fin (n+1) → U[k]) := x ∘ j
  have hWindow (d : ℕ) (hd : d≤n+1) (hd' : 3*d≤2*(n+1)) (s₀ : Fin (n+1))
      (f : (Fin d → U[k]) → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f (x ∘ ginibreCyclicWindowIndex hd s₀) ∂ν)≤
        ENNReal.ofReal D*∫⁻ z, f z ∂Measure.pi (fun _ : Fin d ↦ η) := by
    have hdN : d≤n := by omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hdN
    dsimp only [ν]
    subst n
    have hb' : ((d+b:ℕ)+1:ℝ)≤3*(b+1:ℝ) := by
      exact_mod_cast (show (d+b)+1≤3*(b+1) by omega)
    exact hDom τ hτ d b hb' hSmall s₀ f hf
  have hu : Measurable u := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (e i))
  have hw : Measurable w := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (j i))
  have h := lintegral_ginibreTwoDominatedWindows_le η ν v hv hv₀ ha hD.le hOne
    u w hu hw (hWindow m hm hm' 0) (hWindow l hl hl' s)
  have hSum (x : Fin (n+1) → U[k]) :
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

theorem exists_ginibreSpectralHeatBridge_quartic_le (k : ℕ) (hk : 0<k) (B : ℝ) (hB : 0<B) :
    ∃ T ε C : ℝ, 0<T ∧ 0<ε ∧ 0<C ∧ ∀ (τ : ℝ), 0<τ → ∀ n : ℕ, 1≤n →
      (n+1:ℝ)*τ≤T →
      (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i : Fin (n+1),
        ginibreQuarticStepExponent τ⁻¹ B ε (x i))-1) ∂ginibreSpectralHeatBridge k τ n) ≤
        ENNReal.ofReal (C*((n+1:ℝ)*τ)) := by
  obtain ⟨S,ε,C₀,hS,hε,hC₀,hStep⟩ :=
    exists_ginibreHeatStepQuartic_integral_sub_one_le k hk (2*B) (by positivity)
  obtain ⟨T,D,hT,hD,hBridge⟩ := exists_ginibreSpectralHeatBridge_sum_error_le k
  refine ⟨min S T,ε,D*C₀*Real.exp (C₀*T)/2,lt_min hS hT,hε,by positivity,?_⟩
  intro τ hτ n hn hSmall
  have hτS : τ≤S := by
    have hN : (1:ℝ)≤(n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hN hτ.le).trans (hSmall.trans (min_le_left S T))
  let v := ginibreQuarticStepExponent (k:=k) τ⁻¹ B ε
  have h2 (u : U[k]) : 2*v u = ginibreQuarticStepExponent τ⁻¹ (2*B) ε u := by
    unfold v ginibreQuarticStepExponent
    split_ifs <;> ring
  have hOne : (∫⁻ u, ENNReal.ofReal (Real.exp (2*v u)-1)
        ∂(H[k]).withDensity (ginibreSpectralHeatKernel k τ))≤ENNReal.ofReal (C₀*τ) := by
    simpa only [h2] using hStep τ hτ hτS
  have h := hBridge τ hτ n hn (hSmall.trans (min_le_right _ _)) v (C₀*τ)
    (measurable_ginibreQuarticStepExponent _ _ _)
    (ginibreQuarticStepExponent_nonneg _ _ _ (inv_nonneg.mpr hτ.le) hB.le) (by positivity) hOne
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : Real.exp (C₀*τ*(n+1:ℝ))≤Real.exp (C₀*T) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = C₀*((n+1:ℝ)*τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hSmall.trans (min_le_right _ _)) hC₀.le
  calc
    _ ≤ D*(C₀*τ)*(n+1:ℝ)*Real.exp (C₀*T)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by norm_num)
    _ = _ := by ring

end NHBandPoisson
