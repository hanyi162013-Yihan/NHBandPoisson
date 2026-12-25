module

public import NHBandPoisson.GinibreCentralApproximateIdentity
public import NHBandPoisson.GinibreSpectralBridgeExit

/-! A continuous cutoff supported inside the angular heat chart
removes at most order total bridge time in mass. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)

def ginibreAngularStepCutoff (ε : ℝ) (u : G) : ℝ :=
  min 1 (max 0 ((ε-ginibreAngularStepEnergy u)/(ε/2)))

def ginibreAngularHeatCutoff {I : Type*} [Fintype I] (ε : ℝ) (x : I → G) : ℝ :=
  ∏ i, ginibreAngularStepCutoff ε (x i)

theorem continuous_ginibreAngularHeatCutoff {I : Type*} [Fintype I] (ε : ℝ) :
    Continuous (ginibreAngularHeatCutoff (k:=k) (I:=I) ε) := by
  refine continuous_finsetProd _ (fun i _ ↦ ?_)
  unfold ginibreAngularStepCutoff
  exact continuous_const.min (continuous_const.max
    ((continuous_const.sub (continuous_ginibreAngularStepEnergy.comp (continuous_apply i))).div_const _))

theorem ginibreAngularHeatCutoff_mem_Icc {I : Type*} [Fintype I] (ε : ℝ) (x : I → G) :
    ginibreAngularHeatCutoff ε x∈Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ ↦ le_min zero_le_one (le_max_left _ _)),
    Finset.prod_le_one₀ (fun _ _ ↦ le_min zero_le_one (le_max_left _ _)) (fun _ _ ↦ min_le_left _ _)⟩

theorem ginibreAngularHeatCutoff_eq_one {I : Type*} [Fintype I] {ε : ℝ} (hε : 0<ε)
    (x : I → G) (hx : ∀ i, ginibreAngularStepEnergy (x i)≤ε/2) :
    ginibreAngularHeatCutoff ε x=1 := by
  apply Finset.prod_eq_one
  intro i _
  have h : 1≤(ε-ginibreAngularStepEnergy (x i))/(ε/2) :=
    (le_div_iff₀ (half_pos hε)).mpr (by linarith [hx i])
  exact min_eq_left (h.trans (le_max_right _ _))

theorem ginibreAngularHeatCutoff_eq_zero {I : Type*} [Fintype I] {ε : ℝ} (hε : 0<ε)
    (x : I → G) (i : I) (hi : ε≤ginibreAngularStepEnergy (x i)) :
    ginibreAngularHeatCutoff ε x=0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h : (ε-ginibreAngularStepEnergy (x i))/(ε/2)≤0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (half_pos hε).le
  unfold ginibreAngularStepCutoff
  rw [max_eq_left h,min_eq_right zero_le_one]

set_option maxHeartbeats 1600000 in
theorem exists_ginibreSpectralHeatBridge_cutoff_defect_le (k₀ : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ T C : ℝ, 0<T ∧ 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l : ℕ, 1≤l → (l+1:ℝ)*τ≤T →
      let ν := ginibreSpectralHeatBridge k₀ τ l
      let cut := ginibreAngularHeatCutoff (k:=k₀) (I:=Fin (l+1)) ε
      Integrable (fun x ↦ 1-cut x) ν ∧
      (∫ x, 1-cut x ∂ν)≤C*((l+1:ℝ)*τ) := by
  obtain ⟨T,D,b,hT,hD,hb,hExit⟩ := exists_ginibreSpectralHeatBridge_exit_bound k₀ (ε/2) (half_pos hε)
  refine ⟨T,D/b,hT,div_pos hD hb,?_⟩
  intro τ hτ l hl hSmall ν cut
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k₀ hτ l
  let Ω := Fin (l+1) → ComplexUnitary (Fin k₀)
  let B : Set Ω := {x | ∃ i, ε/2≤ginibreAngularStepEnergy (x i)}
  have hB : MeasurableSet B := by
    have he : B=⋃ i : Fin (l+1), {x : Ω | ε/2≤ginibreAngularStepEnergy (x i)} := by ext x; simp [B]
    rw [he]
    exact MeasurableSet.iUnion (fun i ↦ measurableSet_le measurable_const
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)))
  have hInd := (integrable_const (1:ℝ) (μ:=ν)).indicator hB
  have hDom (x : Ω) : 1-cut x≤B.indicator (fun _ ↦ (1:ℝ)) x := by
    by_cases hx : x∈B
    · rw [Set.indicator_of_mem hx]
      exact sub_le_self _ (ginibreAngularHeatCutoff_mem_Icc ε x).1
    · rw [Set.indicator_of_notMem hx]
      have hFull : ∀ i, ginibreAngularStepEnergy (x i)≤ε/2 := fun i ↦
        le_of_lt (lt_of_not_ge fun hi ↦ hx ⟨i,hi⟩)
      change 1-ginibreAngularHeatCutoff ε x≤0
      rw [ginibreAngularHeatCutoff_eq_one hε x hFull,sub_self]
  have hNonneg (x : Ω) : 0≤1-cut x := sub_nonneg.mpr (ginibreAngularHeatCutoff_mem_Icc ε x).2
  have hCut : Continuous cut := continuous_ginibreAngularHeatCutoff ε
  have hI : Integrable (fun x ↦ 1-cut x) ν :=
    hInd.mono' (continuous_const.sub hCut).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hNonneg x)]; exact hDom x)
  refine ⟨hI,(integral_mono hI hInd hDom).trans ?_⟩
  change (∫ x, B.indicator (1 : Ω → ℝ) x ∂ν)≤_
  rw [integral_indicator_one hB]
  have hTail : ν.real B≤D*(l+1:ℝ)*Real.exp (-b/τ) := by
    have he := hExit τ hτ l hl hSmall
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_measureReal]
    exact he
  have hExp : Real.exp (-b/τ)≤τ/b := by
    rw [neg_div,Real.exp_neg]
    have he : b/τ≤Real.exp (b/τ) := by linarith [Real.add_one_le_exp (b/τ)]
    have hi := one_div_le_one_div_of_le (div_pos hb hτ) he
    simpa only [one_div,inv_div] using hi
  exact hTail.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by ring))

end NHBandPoisson
