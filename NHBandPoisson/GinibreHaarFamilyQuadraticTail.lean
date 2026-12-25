module

public import NHBandPoisson.GinibreCoupledGaussianConcentration

/-! Conditional on its block masses, the Haar eigenline obeys a
simultaneous Chernoff estimate for any finite family of Hermitian forms. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

set_option maxHeartbeats 10000000 in
theorem measure_ginibreConditionalHaarForm_family_tail
    {J : Type*} [Fintype J] (L k : ℕ) (hL : 0<L)
    (A : J→Matrix (Fin L×Fin (k+1)) (Fin L×Fin (k+1)) ℂ) (hA : ∀ j,(A j).IsHermitian)
    (hC : ∀ j,‖A j‖≤1)
    (m : Fin L→ℝ) (hm : ∀ i,0≤m i) (hm₁ : ∑ i,m i=1)
    {ε t z : ℝ} (hε : 0≤ε) (ht : 0≤t) (hz : 0≤z) (hSmall : ε+t≤1)
    (hMass : ∀ i,|(L:ℝ)*m i-1|≤ε) :
    let W := k+1
    let N := (W:ℝ)*L
    let κ := Measure.pi (fun _ : Fin L ↦ kernelSphereLaw (Fin W))
    κ {u | ∃ j,z+3*(ε+t)< |ginibreHermitianForm (A j) (ginibreVectorOfBlockMass m u)-(A j).trace.re/N| }≤
      (L:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-W*min (t^2) t/8)))+
      (Fintype.card J:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-N*min (z^2) z/8))) := by
  intro W N κ
  let U := Fin L→Fin W→ℂ
  let Y := Fin L→ℝ
  let γ := gammaMeasure W 1
  let ν := Measure.pi (fun _ : Fin L ↦ γ)
  let μ := κ.prod ν
  have hW : 0<W := Nat.succ_pos _
  have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hW' zero_lt_one
  let v (u : U) := ginibreVectorOfBlockMass m u
  let w (p : U×Y) := ginibreVectorOfBlockMass (fun i ↦ p.2 i/N) p.1
  let b (u : U) := ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u
  let c (j : J) := (A j).trace.re/N
  let F (j : J) (u : U) := |ginibreHermitianForm (A j) (v u)-c j|
  let G (j : J) (p : U×Y) := |ginibreHermitianForm (A j) (w p)-c j|
  let E : Set U := {u | ∃ j,z+3*(ε+t)<F j u}
  let D (i : Fin L) : Set (U×Y) := {p | (W:ℝ)*t≤|p.2 i-W| }
  let H (j : J) : Set (U×Y) := {p | z≤G j p}
  let g := 2*ENNReal.ofReal (Real.exp (-(W:ℝ)*min (t^2) t/8))
  let d := 2*ENNReal.ofReal (Real.exp (-N*min (z^2) z/8))
  have hv : Measurable v := measurable_ginibreVectorOfBlockMass_uncurry.comp
    ((measurable_const (a:=m)).prodMk measurable_id)
  have hF (j : J) : Measurable (F j) := continuous_abs.measurable.comp
    (((continuous_ginibreHermitianForm (A j)).measurable.comp hv).sub_const _)
  have hE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const (hF j)
  have hfst : MeasurePreserving (Prod.fst : U×Y→U) μ κ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : U×Y→Y) μ ν := measurePreserving_snd
  have hUnit : ∀ᵐ p : U×Y ∂μ,∀ i,directionLengthSq (p.1 i)=1 :=
    hfst.quasiMeasurePreserving.ae (ae_ginibreHaarBlockDirections_unit hW)
  have hEval (i : Fin L) : MeasurePreserving (fun p : U×Y ↦ p.2 i) μ γ :=
    (measurePreserving_eval (μ:=fun _ : Fin L ↦ γ) i).comp hsnd
  have hNonneg : ∀ᵐ p : U×Y ∂μ,∀ i,0≤p.2 i :=
    ae_all_iff.mpr fun i ↦ (hEval i).quasiMeasurePreserving.ae (ae_realShapeGamma_nonneg W 1)
  have hSet : ∀ᵐ p : U×Y ∂μ,p.1∈E → p∈(⋃ i,D i)∪(⋃ j,H j) := by
    filter_upwards [hUnit,hNonneg] with p hp hmass hE'
    by_contra hBad
    have hγ (i : Fin L) : |p.2 i/W-1|≤t := by
      have hNot : ¬(W:ℝ)*t≤|p.2 i-W| := fun hi ↦ hBad (Or.inl (mem_iUnion.mpr ⟨i,hi⟩))
      have he : p.2 i/W-1=(p.2 i-W)/W := by rw [sub_div,div_self hW'.ne']
      rw [he,abs_div,abs_of_pos hW',div_le_iff₀ hW',mul_comm t]
      exact le_of_lt (lt_of_not_ge hNot)
    obtain ⟨j,hj⟩ := hE'
    have hTail : G j p≤z := le_of_lt (lt_of_not_ge fun hj' ↦ hBad (Or.inr (mem_iUnion.mpr ⟨j,hj'⟩)))
    have hDist : ‖w p-b p.1‖≤t :=
      norm_ginibreGaussianBlockCoupling_sub_uniform_le hW hL p.2 hmass p.1 hp ht hγ
    have hObs := abs_ginibreHermitianForm_block_comparison_le hL (A j) (hC j) m (fun i ↦ p.2 i/N)
      hm hm₁ p.1 hp (c j) hε hMass
    let u := ε+‖w p-b p.1‖
    have hu : 0≤u := add_nonneg hε (norm_nonneg _)
    have hu' : u≤ε+t := add_le_add le_rfl hDist
    have hBound : (2+u)*u≤3*(ε+t) := by
      apply mul_le_mul _ hu' hu (by norm_num)
      linarith only [hu',hSmall]
    have hF' : F j p.1≤G j p+(2+u)*u := hObs
    exact (not_lt_of_ge (hF'.trans (add_le_add hTail hBound))) hj
  have hγ (i : Fin L) : μ (D i)≤g := by
    let B : Set ℝ := {y | (W:ℝ)*t≤|y-W| }
    have hB : MeasurableSet B := measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub_const _))
    have hEq : μ (D i)=γ B := (hEval i).measure_preimage hB.nullMeasurableSet
    rw [hEq]
    simpa only [γ,B,g,W,Nat.cast_succ] using measure_abs_gammaBlockMass_deviation_ge_le k ht
  have hGauss (j : J) : μ (H j)≤d := measure_ginibreCoupledGaussianForm_ge_le L k hL (A j) (hA j) (hC j) hz
  change κ E≤(L:ℝ≥0∞)*g+(Fintype.card J:ℝ≥0∞)*d
  rw [← hfst.measure_preimage hE.nullMeasurableSet]
  refine (measure_mono_ae hSet).trans ((measure_union_le _ _).trans ?_)
  apply add_le_add
  · exact (measure_iUnion_fintype_le μ D).trans
      ((Finset.sum_le_sum fun i _ ↦ hγ i).trans_eq (by simp [nsmul_eq_mul]))
  · exact (measure_iUnion_fintype_le μ H).trans
      ((Finset.sum_le_sum fun j _ ↦ hGauss j).trans_eq (by simp [nsmul_eq_mul]))

end NHBandPoisson
