module

public import NHBandPoisson.OriginDensityLimit
public import NHBandPoisson.BulkDensityUnfoldingModulus
public import NHBandPoisson.OpenShortPathSecondMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The origin limit for finite rings transfers to the infinite-length
density and to centers in the shrinking neighborhood used for unfolding. -/

@[expose] public section

open Filter Metric
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1050000 in
theorem tendsto_bulkMeanDensityLimit_at_zero :
    Tendsto (fun W : ℕ ↦ bulkMeanDensityLimit W 0) atTop (𝓝 (1/Real.pi)) := by
  let n (W : ℕ) := W-2
  let k (W : ℕ) := W^2-1
  have hRef : ∀ᶠ W : ℕ in atTop, n W+2=W ∧ k W+1=W^2 ∧ 6≤W^2 := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with W hW
    have hh : 9≤W^2 := by simpa only [pow_two] using Nat.mul_le_mul hW hW
    dsimp only [n,k]
    omega
  have hWide : Tendsto (fun W ↦ n W+2) atTop atTop :=
    tendsto_id.congr' (hRef.mono fun _ h ↦ h.1.symm)
  have hLen : ∀ᶠ W : ℕ in atTop,4≤k W+1 := hRef.mono fun _ h ↦ h.2.1 ▸ (by omega)
  have hGrowth : Tendsto (fun W : ℝ ↦ Real.log W/W) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hLog := (hGrowth.const_mul (3:ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSize : Tendsto (fun W : ℕ ↦ Real.log ((((n W+2)*(k W+1):ℕ):ℝ))/((n W+2:ℕ):ℝ))
      atTop (𝓝 0) := by
    simp only [mul_zero] at hLog
    refine hLog.congr' (hRef.mono fun W h ↦ ?_)
    change 3*(Real.log (W:ℝ)/W)=Real.log ((((n W+2)*(k W+1):ℕ):ℝ))/((n W+2:ℕ):ℝ)
    rw [h.1,h.2.1,← pow_succ',Nat.cast_pow,Real.log_pow,mul_div_assoc]
    norm_num
  have hD := tendsto_finiteRingDensity_at_zero_of_logSize n k hWide hLen hSize
  have hFin : Tendsto (fun W : ℕ ↦ (finiteRingDensity W (W^2) 0).toReal) atTop (𝓝 (1/Real.pi)) :=
    hD.congr' (hRef.mono fun W h ↦ by
      change (finiteRingDensity (n W+2) (k W+1) 0).toReal=(finiteRingDensity W (W^2) 0).toReal
      rw [h.1,h.2.1])
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate (δ := 1/2) (by norm_num) (by norm_num)
  have hTail : Tendsto (fun W : ℕ ↦ C*(W:ℝ)^636*Real.exp (-c*(W:ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 636 c hc).const_mul C).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,Real.rpow_ofNat,mul_assoc,mul_zero] using h
  rw [Metric.tendsto_nhds] at hFin ⊢
  intro ε hε
  filter_upwards [hFin (ε/2) (by positivity), (tendsto_order.mp hTail).2 (ε/2) (by positivity),
    hRef,eventually_ge_atTop (1:ℕ)] with W hF hT hW hOne
  have hWp : 0<W := by omega
  have hz : (0:ℂ)∈bulk (1/2) := by change ‖(0:ℂ)‖^2≤1-1/2; norm_num
  have h := hRate W hWp (W^2) hW.2.2 0 hz
  rw [Nat.cast_pow,show -c*(W:ℝ)^2/(W:ℝ)=-c*(W:ℝ) by field_simp] at h
  rw [Real.dist_eq] at hF ⊢
  calc
    _ ≤ |bulkMeanDensityLimit W 0-(finiteRingDensity W (W^2) 0).toReal|+
        |(finiteRingDensity W (W^2) 0).toReal-1/Real.pi| := abs_sub_le _ _ _
    _ < ε := by rw [abs_sub_comm (bulkMeanDensityLimit W 0)]; linarith only [h,hT,hF]

set_option maxHeartbeats 600000 in
theorem tendsto_bulkMeanDensityLimit_near_zero {ι : Type*} {l : Filter ι} (W : ι → ℕ) (z : ι → ℂ)
    (hW : Tendsto W l atTop)
    (hScale : Tendsto (fun a ↦ ‖z a‖*(W a:ℝ)*Real.sqrt (Real.log (2*(W a:ℝ)))) l (𝓝 0)) :
    Tendsto (fun a ↦ bulkMeanDensityLimit (W a) (z a)) l (𝓝 (1/Real.pi)) := by
  let δ : ℝ := 1/2
  have hδ : 0<δ := by norm_num [δ]
  have hδ' : δ<1 := by norm_num [δ]
  obtain ⟨C,hC,B,hB,D,hD,M,hUpper,_,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  have hMod := bulkMeanDensityLimit_unfolding_modulus hδ hδ' hC hB hUpper
  have h₀ : (0:ℂ)∈bulk δ := by change ‖(0:ℂ)‖^2≤1-δ; norm_num [δ]
  have hBase := tendsto_bulkMeanDensityLimit_at_zero.comp hW
  rw [Metric.tendsto_nhds] at hBase ⊢
  intro ε hε
  obtain ⟨θ,hθ,hOsc⟩ := hMod (ε/2) (by positivity)
  filter_upwards [hBase (ε/2) (by positivity), (tendsto_order.mp hScale).2 θ hθ,
    (tendsto_atTop.mp hW) 1] with a ha hθa hWa
  have h := hOsc (W a) (by omega) 0 h₀ (z a) hθa.le
  rw [zero_add] at h
  rw [Real.dist_eq] at ha ⊢
  change |bulkMeanDensityLimit (W a) 0-1/Real.pi|<ε/2 at ha
  exact (abs_sub_le _ (bulkMeanDensityLimit (W a) 0) _).trans_lt (by linarith)

end NHBandPoisson
