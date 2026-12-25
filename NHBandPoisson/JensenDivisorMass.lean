module

public import NHBandPoisson.JensenOuterDivisor
public import NHBandPoisson.ComplexDiskDerivativeBound

/-! Average Jensen's formula in radius to control the mass of the
interior divisor by the absolute logarithm and the outer pole mass. -/

@[expose] public section

open MeasureTheory Metric Set Real MeromorphicOn
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1100000 in
private theorem exists_radius_circleAverage_abs_lt_of_mass {f : ℂ → ℂ}
    (hf : Measurable f) (hM : Meromorphic f) (c : ℂ) {a b R A ε : ℝ}
    (ha : 0≤a) (hab : a≤b) (hR : b≤R) (hA : 0<A) (hArea : A≤a*(2*π)*(b-a))
    (hε : 0<ε)
    (hFin : (∫⁻ z in ball c R, ENNReal.ofReal |Real.log ‖f z‖|)≠⊤) :
    ∃ r∈Ioo a b, circleAverage (fun z ↦ |Real.log ‖f z‖|) c r <
      (((∫⁻ z in ball c R, ENNReal.ofReal |Real.log ‖f z‖|).toReal)+ε)/A := by
  let M := ∫⁻ z in ball c R, ENNReal.ofReal |Real.log ‖f z‖|
  let C := (M.toReal+ε)/A
  let F (z : ℂ) := |Real.log ‖f z‖|
  let g (z : ℂ) := F (z+c)
  have hC : 0<C := by unfold C; positivity
  have hL : Measurable (fun z ↦ Real.log ‖f z‖) := Real.measurable_log.comp hf.norm
  have hF : Measurable F := by simpa only [F,Real.norm_eq_abs] using hL.norm
  have hg : Measurable g := hF.comp (continuous_id.add continuous_const).measurable
  have hInt (r : ℝ) (_ : r∈Ioo a b) : CircleIntegrable g 0 r := by
    have hI : CircleIntegrable (fun z ↦ Real.log ‖f z‖) c r :=
      MeromorphicOn.circleIntegrable_log_norm (fun z _ ↦ hM z)
    have hI' : CircleIntegrable F c r := hI.abs
    have he (t : ℝ) : circleMap 0 r t+c=circleMap c r t := by simp [circleMap,add_comm]
    simpa only [CircleIntegrable,Function.comp_apply,g,he] using hI'
  by_contra! hFalse
  have hAvg (r : ℝ) (hr : r∈Ioo a b) : C≤circleAverage g 0 r := by
    have hh := hFalse r hr
    change C≤circleAverage F c r at hh
    rw [← circleAverage_map_add_const] at hh
    exact hh
  have hAnn := ofReal_mul_le_lintegral_annulus_of_circleAverage_le hg (fun _ ↦ abs_nonneg _)
    ha hab hC.le hInt hAvg
  have hB : (∫⁻ z in {z : ℂ | ‖z‖∈Ioo a b}, ENNReal.ofReal (g z))≤M := by
    refine le_trans (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl)
      (le_of_eq (lintegral_add_center_ball hF.ennreal_ofReal c R))
    intro z hz
    rw [mem_ball,dist_zero_right]
    exact hz.2.trans_le hR
  have hLo : M.toReal+ε≤a*(2*π)*C*(b-a) := by
    have he : M.toReal+ε=A*C := by unfold C; field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_right hArea hC.le).trans_eq (by ring)
  have hHi : ENNReal.ofReal (M.toReal+ε)≤M := (ENNReal.ofReal_le_ofReal hLo).trans (hAnn.trans hB)
  have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hFin).mpr hHi
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  linarith

set_option maxHeartbeats 1400000 in
theorem divisorAbsMass_le_logMass_and_poles {f : ℂ → ℂ}
    (hf : Measurable f) (hM : Meromorphic f) (c : ℂ) {R : ℝ} (hR : 0<R) :
    let d := divisor f (closedBall c (3*R))
    let t := (d.finiteSupport (isCompact_closedBall c (3*R))).toFinset
    let D := divisor f (closedBall c (4*R))
    let s := (D.finiteSupport (isCompact_closedBall c (4*R))).toFinset
    let N := ∑ u ∈ s, max 0 (-(D u:ℝ))
    let K := 2/(π*Real.log (15/13))
    ENNReal.ofReal (∑ u ∈ t, |(d u:ℝ)|) ≤
      ENNReal.ofReal (K/R^2)*(∫⁻ z in ball c (4*R), ENNReal.ofReal |Real.log ‖f z‖|)+
        ENNReal.ofReal (2*N) := by
  classical
  intro d t D s N K
  let M := ∫⁻ z in ball c (4*R), ENNReal.ofReal |Real.log ‖f z‖|
  have hGap : 0<Real.log (15/13) := Real.log_pos (by norm_num)
  have hK : 0<K := by unfold K; positivity
  have hN : 0≤N := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  by_cases hFin : M=⊤
  · change _≤ENNReal.ofReal (K/R^2)*M+_
    rw [hFin,ENNReal.mul_top (by positivity : ENNReal.ofReal (K/R^2)≠0),top_add]
    exact le_top
  have hAux : (∑ u ∈ t, |(d u:ℝ)|) ≤ (K/R^2)*M.toReal+2*N := by
    apply le_of_forall_pos_le_add
    intro η hη
    let e := η*R^2/K
    have he : 0<e := by unfold e; positivity
    obtain ⟨a,ha,hA⟩ := exists_radius_circleAverage_abs_lt_of_mass hf hM c
      (a := 3*R) (b := 13*R/4) (R := 4*R) (A := π*R^2) (ε := e)
      (by positivity) (by linarith) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg R)]) he hFin
    obtain ⟨b,hb,hB⟩ := exists_radius_circleAverage_abs_lt_of_mass hf hM c
      (a := 15*R/4) (b := 4*R) (R := 4*R) (A := π*R^2) (ε := e)
      (by positivity) (by linarith) le_rfl (by positivity)
      (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg R)]) he hFin
    have hab : a≤b := by linarith [ha.2,hb.1]
    have ha₀ : 0<a := by linarith [ha.1]
    have hb₀ : 0<b := ha₀.trans_le hab
    have hL : Real.log (15/13) ≤ Real.log b-Real.log a := by
      rw [← Real.log_div hb₀.ne' ha₀.ne']
      apply Real.log_le_log (by norm_num)
      exact (le_div_iff₀ ha₀).mpr (by linarith [ha.2,hb.1])
    have hJ := divisorAbsMass_mul_log_gap_le hM c (show 0<3*R by positivity) ha.1.le hab hb.2.le
    have hInt (x : ℝ) :
        |circleAverage (fun z ↦ Real.log ‖f z‖) c x|≤circleAverage (fun z ↦ |Real.log ‖f z‖|) c x :=
      Real.abs_circleAverage_le_circleAverage_abs
    let S := ∑ u ∈ t, |(d u:ℝ)|
    change S*(Real.log b-Real.log a) ≤ _ + _ + 2*N*(Real.log b-Real.log a) at hJ
    have hCount : (S-2*N)*(Real.log b-Real.log a)≤2*((M.toReal+e)/(π*R^2)) := by
      linarith [(hInt a).trans hA.le,(hInt b).trans hB.le]
    by_cases hS : S≤2*N
    · linarith [mul_nonneg (show 0≤K/R^2 by positivity) M.toReal_nonneg]
    · have ht : 0≤S-2*N := by linarith
      have hX := (mul_le_mul_of_nonneg_left hL ht).trans hCount
      have hW : S-2*N ≤ (K/R^2)*(M.toReal+e) := by
        apply (le_div_iff₀ hGap).mpr at hX
        convert hX using 1
        unfold K
        field_simp
        <;> ring
      have hEta : (K/R^2)*e=η := by unfold e; field_simp
      rw [mul_add,hEta] at hW
      linarith
  change ENNReal.ofReal (∑ u ∈ t, |(d u:ℝ)|) ≤ ENNReal.ofReal (K/R^2)*M+ENNReal.ofReal (2*N)
  rw [← ENNReal.ofReal_toReal hFin,← ENNReal.ofReal_mul (by positivity : 0≤K/R^2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hAux

end NHBandPoisson
