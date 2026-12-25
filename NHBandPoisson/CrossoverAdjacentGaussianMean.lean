module

public import NHBandPoisson.CrossoverAdjacentGaussianWindow
public import NHBandPoisson.CrossoverCompactStandardLogMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fixed-memory adjacent Gaussian score means converge to the
stationary autoregressive means for continuous scores of polynomial growth. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

theorem tendsto_crossoverBackwardWindowWeights_square_sum (a b : ℝ) (ha : |a|<1) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin N,(crossoverBackwardWindowWeights a b j)^2)
      atTop (𝓝 (b^2/(1-a^2))) := by
  have hP : 0 < (1-|a|)*(1+|a|) := mul_pos (sub_pos.mpr ha) (by positivity)
  have ha₂ : a^2<1 := by nlinarith only [sq_abs a,hP]
  have hSeries (N : ℕ) :
      (∑ j : Fin N,(crossoverBackwardWindowWeights a b j)^2)=b^2*∑ j∈Finset.range N,(a^2)^j := by
    let f (j : Fin N) := (crossoverBackwardWindowWeights a b j)^2
    change (∑ j,f j)=_
    rw [← Equiv.sum_comp (Fin.revPerm (n:=N)) f,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.val≤N-1 := by have := j.isLt; omega
    have hv : (Fin.revPerm j).val=N-1-j.val := by simp [Fin.val_rev]; omega
    simp only [f,crossoverBackwardWindowWeights,hv,Nat.sub_sub_self hj,mul_pow,pow_right_comm a j.val 2]
  have h := ((hasSum_geometric_of_lt_one (sq_nonneg a) ha₂).tendsto_sum_nat).const_mul (b^2)
  simpa only [hSeries,div_eq_mul_inv] using h

set_option maxHeartbeats 4900000 in
theorem tendsto_integral_crossoverAdjacentWindowReadout_gaussian
    {I : Type*} [Fintype I] (a b : ℝ) (ha : |a|<1)
    (F : ((I→ℝ)×(I→ℝ))→ℝ) (hF : Continuous F) {d : ℕ} (hd : 0<d) {D : ℝ} (hD : 0≤D)
    (hGrowth : ∀ x,‖F x‖≤D*‖x‖^d) :
    let γ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let r := Real.sqrt (b^2/(1-a^2))
    Tendsto (fun N : ℕ ↦ ∫ x,F (crossoverAdjacentWindowReadout a b x)
      ∂Measure.pi (fun _ : Fin (N+1) ↦ γ)) atTop
      (𝓝 (∫ x,F (r • x.2,b • x.1+(a*r) • x.2) ∂γ.prod γ)) := by
  intro γ r
  let V := I→ℝ
  let rₙ (N : ℕ) := Real.sqrt (∑ j : Fin N,(crossoverBackwardWindowWeights a b j)^2)
  let M := γ.prod γ
  let Z (s : ℝ) (x : V×V) := (s • x.2,b • x.1+(a*s) • x.2)
  have hZ (s : ℝ) : Continuous (Z s) :=
    (continuous_snd.const_smul s).prodMk ((continuous_fst.const_smul b).add (continuous_snd.const_smul (a*s)))
  have hInt (N : ℕ) :
      (∫ x,F (crossoverAdjacentWindowReadout a b x) ∂Measure.pi (fun _ : Fin (N+1) ↦ γ))=
      ∫ x,F (Z (rₙ N) x) ∂M := by
    have hg : Measurable (crossoverAdjacentWindowReadout a b (N:=N) (E:=V)) := by
      rw [← show (⇑(crossoverAdjacentWindowReadoutCLM (N:=N) (E:=V) a b))=
        crossoverAdjacentWindowReadout a b from funext (crossoverAdjacentWindowReadoutCLM_apply a b)]
      exact (crossoverAdjacentWindowReadoutCLM a b).continuous.measurable
    rw [← integral_map hg.aemeasurable hF.measurable.aestronglyMeasurable,
      map_crossoverAdjacentWindowReadout_gaussian,integral_map (hZ _).measurable.aemeasurable
        hF.measurable.aestronglyMeasurable]
  simp_rw [hInt]
  have hr : Tendsto rₙ atTop (𝓝 r) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_crossoverBackwardWindowWeights_square_sum a b ha)
  let R := r+1
  let B := |b|+(1+|a|)*R
  have hR : 0<R := by dsimp only [R,r]; positivity
  have hB : 0≤B := by dsimp only [B]; positivity
  let U (x : V×V) := (D*B^d)*(‖x.1‖^d+‖x.2‖^d)
  have hG : MemLp (id:V→V) (d:ℝ≥0∞) γ := memLp_id_gaussianPi (by simp)
  have h₁ : MemLp (Prod.fst : V×V→V) (d:ℝ≥0∞) M := hG.comp_measurePreserving
    (measurePreserving_fst (μ:=γ) (ν:=γ))
  have h₂ : MemLp (Prod.snd : V×V→V) (d:ℝ≥0∞) M := hG.comp_measurePreserving
    (measurePreserving_snd (μ:=γ) (ν:=γ))
  have hU : Integrable U M :=
    (h₁.integrable_norm_pow'.add h₂.integrable_norm_pow').const_mul _
  apply tendsto_integral_filter_of_dominated_convergence U
  · exact Eventually.of_forall fun N ↦ (hF.comp (hZ (rₙ N))).measurable.aestronglyMeasurable
  · filter_upwards [hr.eventually_le_const (show r<R by dsimp only [R]; linarith)] with N hNR
    refine ae_of_all _ fun x ↦ ?_
    have hN₀ : 0≤rₙ N := Real.sqrt_nonneg _
    have hNorm : ‖Z (rₙ N) x‖≤B*‖x‖ := by
      apply (norm_prod_le_iff).mpr
      constructor
      · change ‖rₙ N • x.2‖≤_
        rw [norm_smul,Real.norm_of_nonneg hN₀]
        have hRB : R≤B := by dsimp only [B]; nlinarith only [abs_nonneg b, mul_nonneg (abs_nonneg a) hR.le]
        exact mul_le_mul (hNR.trans hRB) (le_max_right _ _) (norm_nonneg _) hB
      · change ‖b • x.1+(a*rₙ N) • x.2‖≤_
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hN₀]
        calc
          _ ≤ |b| * ‖x‖+(|a| * R)*‖x‖ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul (mul_le_mul_of_nonneg_left hNR (abs_nonneg _)) (le_max_right _ _) (norm_nonneg _)
                (mul_nonneg (abs_nonneg _) hR.le))
          _ ≤ B*‖x‖ := by
            rw [← add_mul]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            dsimp only [B]
            linarith
    have hMax : ‖x‖^d≤‖x.1‖^d+‖x.2‖^d := by
      rw [Prod.norm_def]
      rcases le_total ‖x.1‖ ‖x.2‖ with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ D*‖Z (rₙ N) x‖^d := hGrowth _
      _ ≤ D*(B*‖x‖)^d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hNorm d) hD
      _ = (D*B^d)*‖x‖^d := by rw [mul_pow,mul_assoc]
      _ ≤ U x := mul_le_mul_of_nonneg_left hMax (by positivity)
  · exact hU
  · exact ae_of_all _ fun x ↦ hF.continuousAt.tendsto.comp
      ((hr.smul tendsto_const_nhds).prodMk_nhds
        (tendsto_const_nhds.add ((hr.const_mul a).smul tendsto_const_nhds)))

end NHBandPoisson
