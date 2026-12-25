module

public import NHBandPoisson.GinibreScalarReferenceChart
public import NHBandPoisson.GinibreWishartOperatorEnergy

/-! The retained radial operator-norm tube has probability tending to
one under the scaled Wishart reference law in the wide band regime. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Filter Set
open scoped ENNReal Matrix.Norms.L2Operator BigOperators Topology

namespace NHBandPoisson

set_option maxHeartbeats 4900000 in
theorem exists_measure_ginibreScalarWishartTube_compl_le (k : ℕ) {d : ℝ} (hd : 0<d) :
    ∃ C>0,∀ l W : ℕ,0<W →
      let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
      ν (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ≤ENNReal.ofReal (C*((l+1:ℝ)/W)) := by
  obtain ⟨A,hA,H⟩ := exists_lintegral_pow_ginibreWishartOperatorEnergy_le (k:=k+1) (by omega) 1
  let b := min 1 (d^2)
  have hb : 0<b := lt_min zero_lt_one (pow_pos hd _)
  refine ⟨A/b,div_pos hA hb,?_⟩
  intro l W hW ν
  let E := ginibreWishartFieldClippedOperatorEnergy (k:=k+1) (J:=Fin (l+1))
  let f (x : Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ) := ENNReal.ofReal (E x)
  have hf : Measurable f := measurable_ginibreWishartFieldClippedOperatorEnergy.ennreal_ofReal
  have hSub : (ginibreScalarWishartTube (k:=k) (l:=l) d)ᶜ⊆{x | ENNReal.ofReal b≤f x} := by
    intro x hx
    change ¬(∀ i : Fin (l+1),‖x i-1‖≤d) at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    apply ENNReal.ofReal_le_ofReal
    change b≤∑ i, min 1 (‖x i-1‖^2)
    let e (j : Fin (l+1)) := min 1 (‖x j-1‖^2)
    have he : e i≤∑ j,e j := Finset.single_le_sum
      (fun j _ ↦ (show 0≤e j from le_min zero_le_one (sq_nonneg _))) (Finset.mem_univ i)
    exact (min_le_min le_rfl (pow_le_pow_left₀ hd.le hi.le 2)).trans he
  have hM : (∫⁻ x,f x ∂ν)≤ENNReal.ofReal (A*((l+1:ℝ)/W)) := by
    simpa only [pow_one,Fintype.card_fin,Nat.cast_succ] using H (J:=Fin (l+1)) hW
  refine (measure_mono hSub).trans ?_
  refine (meas_ge_le_lintegral_div (μ:=ν) hf.aemeasurable (ENNReal.ofReal_pos.mpr hb).ne'
    ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.div_le_div_right hM _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hb]
  congr 1
  ring

theorem tendsto_ginibreScalarWishartTube_mass (k : ℕ) {d : ℝ} (hd : 0<d)
    (l W : ℕ→ℕ) (hW : ∀ᶠ n in atTop,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))).real
        (ginibreScalarWishartTube (k:=k) (l:=l n) d)) atTop (𝓝 1) := by
  obtain ⟨C,hC,H⟩ := exists_measure_ginibreScalarWishartTube_compl_le k hd
  let ν (n : ℕ) := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
  let A (n : ℕ) := ginibreScalarWishartTube (k:=k) (l:=l n) d
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_ginibreScalarWishartTube d
  have hTail : Tendsto (fun n ↦ (ν n).real (A n)ᶜ) atTop (𝓝 0) := by
    have h := hRatio.const_mul C
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hW] with n hn
    have hB := H (l n) (W n) hn
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
    let _ : IsProbabilityMeasure (ν n) := by unfold ν; infer_instance
    change (ν n) (A n)ᶜ≤_ at hB
    have hTop := measure_ne_top (ν n) (A n)ᶜ
    rw [← ofReal_measureReal hTop] at hB
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB
  have hRel (n : ℕ) : (ν n).real (A n)=1-(ν n).real (A n)ᶜ := by
    let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
      isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
    let _ : IsProbabilityMeasure (ν n) := by unfold ν; infer_instance
    have h := measureReal_add_measureReal_compl (μ:=ν n) (hm n)
    rw [probReal_univ] at h
    linarith only [h]
  exact (by simpa only [sub_zero] using tendsto_const_nhds.sub hTail :
    Tendsto (fun n ↦ 1-(ν n).real (A n)ᶜ) atTop (𝓝 1)).congr (fun n ↦ (hRel n).symm)

end NHBandPoisson
