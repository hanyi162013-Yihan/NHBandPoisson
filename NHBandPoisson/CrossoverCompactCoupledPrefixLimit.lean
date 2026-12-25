module

public import NHBandPoisson.CrossoverCompactHeatGaussianCoupling
public import NHBandPoisson.CrossoverCompactProductCouplingBound
public import NHBandPoisson.CrossoverCompactCoupledStepEnergy
public import NHBandPoisson.FiniteProductMismatchCount
public import NHBandPoisson.GinibreBridgeOneStep

/-! The coupling of free heat steps with Gaussian steps is uniformly
accurate over every ordered prefix in a bounded total-time window. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

private theorem measure_le_of_energy_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X→ℝ) (hf : Measurable f) {a b : ℝ} (ha : 0<a)
    (h : (∫⁻ x,ENNReal.ofReal ((f x)^2) ∂μ)≤ENNReal.ofReal b) :
    μ {x | a≤f x}≤ENNReal.ofReal (b/a^2) := by
  have hS : {x | a≤f x}⊆{x | ENNReal.ofReal (a^2)≤ENNReal.ofReal ((f x)^2)} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hx 2)
  have hg : Measurable (fun x ↦ ENNReal.ofReal ((f x)^2)) := (hf.pow_const _).ennreal_ofReal
  have hM := meas_ge_le_lintegral_div (μ:=μ) hg.aemeasurable
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha)]
  exact (measure_mono hS).trans (hM.trans (ENNReal.div_le_div_right h _))

set_option maxHeartbeats 9000000 in
theorem exists_crossoverCompactFreeHeatGaussianPrefixCoupling_rate (k : ℕ) (hk : 0<k)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (A : ℝ) (hA : 0<A) (hAL : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A) :
    let G := ComplexUnitary (Fin k)
    let X := Fin k×Fin k→ℝ
    let E n := @ginibreHermitianCoordinateExp k ∘ crossoverCompactHeatCoordinates (t n)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ ProbabilityTheory.gaussianReal 0 1)
    ∃ (C : ℕ→Measure (G×X)) (K : ℝ), 0<K ∧
      (∀ n,(C n).map Prod.fst=η n) ∧ (∀ n,(C n).map Prod.snd=γ) ∧
      (∀ᶠ n in atTop,C n {p | p.1≠E n p.2}≤ENNReal.ofReal (K*t n)) ∧
      ∀ ε>0,Tendsto (fun n ↦
        (Measure.pi (fun _ : Fin (L n) ↦ C n)) {x | ∃ j : Fin (L n+1),
          let u := ginibreOrderedFinProduct (Prod.fst ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
          let v := ginibreOrderedFinProduct (E n ∘ Prod.snd ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
          ε≤ginibreUnitaryChordalLength (u⁻¹*v)}) atTop (𝓝 0) := by
  intro G X E η γ
  classical
  obtain ⟨C,K,hK,h₁,h₂,hMis,_⟩ := exists_crossoverCompactHeatStep_gaussianCoupling k t ht hT
  obtain ⟨T,D,hDT,hD,hHeat⟩ := exists_lintegral_crossoverCompactHeatStep_energy_sq_le k hk
  obtain ⟨F,hF,hGauss⟩ := exists_lintegral_crossoverCompactGaussianStep_energy_sq_le k
  let r n := Real.sqrt (Real.sqrt (Real.sqrt (t n)))
  let b n := Real.sqrt (Real.sqrt (t n))
  have hr (n : ℕ) : 0<r n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (ht n)))
  have hb (n : ℕ) : 0<b n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (ht n))
  have hbSq (n : ℕ) : (b n)^2=Real.sqrt (t n) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hRoot : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Real.sqrt_zero] using hT.sqrt.sqrt.sqrt
  let good (n : ℕ) := {p : G×X | ginibreAngularStepEnergy p.1<b n ∧ ginibreAngularStepEnergy (E n p.2)<b n}
  let mis (n : ℕ) := {p : G×X | p.1≠E n p.2}
  let μ n := Measure.pi (fun _ : Fin (L n) ↦ C n)
  have hE (n : ℕ) : Measurable (E n) := (continuous_ginibreHermitianCoordinateExp.comp
    (continuous_crossoverCompactHeatCoordinates (t n))).measurable
  have hg₁ (n : ℕ) : Measurable (fun p : G×X ↦ ginibreAngularStepEnergy p.1) :=
    measurable_ginibreAngularStepEnergy.comp measurable_fst
  have hg₂ (n : ℕ) : Measurable (fun p : G×X ↦ ginibreAngularStepEnergy (E n p.2)) :=
    measurable_ginibreAngularStepEnergy.comp ((hE n).comp measurable_snd)
  have hGood (n : ℕ) : MeasurableSet (good n) :=
    (measurableSet_lt (hg₁ n) measurable_const).inter (measurableSet_lt (hg₂ n) measurable_const)
  have hM (n : ℕ) : MeasurableSet (mis n) :=
    (measurableSet_eq_fun measurable_fst ((hE n).comp measurable_snd)).compl
  have hp (n : ℕ) : IsProbabilityMeasure (C n) := by
    have h : IsProbabilityMeasure ((C n).map Prod.fst) := h₁ n ▸
      isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp h
  refine ⟨C,K,hK,h₁,h₂,hMis,fun ε hε ↦ ?_⟩
  let B n := {x : Fin (L n)→G×X | ∃ i,x i∉good n}
  let J n := {x : Fin (L n)→G×X |
    ENNReal.ofReal (ε/(2*r n))≤(finiteProductMismatchCount (mis n) x:ℝ≥0∞)}
  let U n := ENNReal.ofReal ((D+F)*A*Real.sqrt (t n)+K*A*(2*r n)/ε)
  have hU : Tendsto U atTop (𝓝 0) := by
    have hh := (hT.sqrt.const_mul ((D+F)*A)).add
      (((hRoot.const_mul 2).const_mul (K*A)).div_const ε)
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    simpa only [U,Function.comp_def,Real.sqrt_zero,mul_zero,zero_div,add_zero,ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hAL,hMis,hT.eventually_lt_const hDT] with n hn hmn htT
  let : IsProbabilityMeasure (C n) := hp n
  have hCover : {x : Fin (L n)→G×X | ∃ j : Fin (L n+1),
      let u := ginibreOrderedFinProduct (Prod.fst ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
      let v := ginibreOrderedFinProduct (E n ∘ Prod.snd ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
      ε≤ginibreUnitaryChordalLength (u⁻¹*v)} ⊆ B n ∪ J n := by
    rintro x ⟨j,hj⟩
    by_cases hx : x∈B n
    · exact Or.inl hx
    right
    let u := Prod.fst ∘ x
    let v := E n ∘ Prod.snd ∘ x
    have hStep (i : Fin (L n)) : ginibreUnitaryChordalLength ((u i)⁻¹*v i)≤2*r n := by
      have hG : x i∈good n := by
        by_contra hi
        exact hx ⟨i,hi⟩
      exact (ginibreUnitaryChordalLength_inv_mul_le_step_lengths _ _).trans
        ((add_le_add (Real.sqrt_le_sqrt hG.1.le) (Real.sqrt_le_sqrt hG.2.le)).trans_eq (by
          rw [two_mul]))
    have hBound := ginibreUnitaryChordalLength_inv_mul_orderedPrefix_le_mismatches
      (show j.val≤L n by omega) u v hStep
    have hCard : (Finset.univ.filter fun i ↦ u i≠v i).card=finiteProductMismatchCount (mis n) x := by
      unfold finiteProductMismatchCount
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    rw [hCard] at hBound
    have hCount : ε/(2*r n)≤(finiteProductMismatchCount (mis n) x:ℝ) := by
      apply (div_le_iff₀ (mul_pos zero_lt_two (hr n))).mpr
      exact hj.trans hBound
    exact (ENNReal.ofReal_le_ofReal hCount).trans_eq (ENNReal.ofReal_natCast _)
  have hBad₁ : C n {p : G×X | b n≤ginibreAngularStepEnergy p.1}≤
      ENNReal.ofReal (D*(t n)^2/(b n)^2) := by
    apply measure_le_of_energy_sq (C n) _ (hg₁ n) (hb n)
    have h := lintegral_map (μ:=C n)
      ((measurable_ginibreAngularStepEnergy.pow_const 2).ennreal_ofReal) measurable_fst
    rw [h₁ n] at h
    exact h.symm.trans_le (hHeat (t n) (ht n) htT.le)
  have hBad₂ : C n {p : G×X | b n≤ginibreAngularStepEnergy (E n p.2)}≤
      ENNReal.ofReal (F*(t n)^2/(b n)^2) := by
    apply measure_le_of_energy_sq (C n) _ (hg₂ n) (hb n)
    have hg : Measurable (fun x : X ↦ ENNReal.ofReal ((ginibreAngularStepEnergy (E n x))^2)) :=
      (((measurable_ginibreAngularStepEnergy.comp (hE n)).pow_const _).ennreal_ofReal)
    have h := lintegral_map (μ:=C n) hg measurable_snd
    rw [h₂ n] at h
    exact h.symm.trans_le (hGauss (t n) (ht n))
  have hBad : C n (good n)ᶜ≤ENNReal.ofReal ((D+F)*t n*Real.sqrt (t n)) := by
    have hSub : (good n)ᶜ⊆{p : G×X | b n≤ginibreAngularStepEnergy p.1} ∪
        {p : G×X | b n≤ginibreAngularStepEnergy (E n p.2)} := by
      intro p hp
      change ¬(ginibreAngularStepEnergy p.1<b n ∧ ginibreAngularStepEnergy (E n p.2)<b n) at hp
      simpa only [mem_union,mem_ofPred_eq,not_lt] using not_and_or.mp hp
    refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hBad₁ hBad₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),hbSq n]
    congr 1
    have hs := Real.sq_sqrt (ht n).le
    field_simp [(Real.sqrt_pos.mpr (ht n)).ne']
    nlinarith only [hs]
  have hB : μ n (B n)≤ENNReal.ofReal ((D+F)*A*Real.sqrt (t n)) := by
    have hm := measure_ginibreBridge_any_exit_le (μ n) (C n) (D := 1) (fun i ↦ by
      rw [(measurePreserving_eval (fun _ : Fin (L n) ↦ C n) i).map_eq,one_smul]) (hGood n)
    rw [Fintype.card_fin,mul_one] at hm
    refine hm.trans ((mul_le_mul' le_rfl hBad).trans ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (D+F)*((L n:ℝ)*t n)*Real.sqrt (t n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity))
        (Real.sqrt_nonneg _)
  have hJ : μ n (J n)≤ENNReal.ofReal (K*A*(2*r n)/ε) := by
    have hP : 0<ε/(2*r n) := div_pos hε (mul_pos zero_lt_two (hr n))
    have h := measure_finiteProductMismatchCount_ge_le (C n) (hM n) (L n)
      (ENNReal.ofReal_pos.mpr hP).ne' ENNReal.ofReal_ne_top
    refine h.trans ((ENNReal.div_le_div_right (mul_le_mul' le_rfl hmn) _).trans ?_)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_div_of_pos hP]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K*((L n:ℝ)*t n))*(2*r n)/ε := by field_simp [hε.ne',(hr n).ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK.le) (by positivity)) hε.le
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ((add_le_add hB hJ).trans_eq ?_))
  exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm

theorem exists_crossoverCompactFreeHeatGaussianPrefixCoupling (k : ℕ) (hk : 0<k)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (hT : Tendsto t atTop (𝓝 0))
    (L : ℕ→ℕ) (A : ℝ) (hA : 0<A) (hAL : ∀ᶠ n in atTop,(L n:ℝ)*t n≤A) :
    let G := ComplexUnitary (Fin k)
    let X := Fin k×Fin k→ℝ
    let E n := @ginibreHermitianCoordinateExp k ∘ crossoverCompactHeatCoordinates (t n)
    let η n := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k (t n))
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ ProbabilityTheory.gaussianReal 0 1)
    ∃ C : ℕ→Measure (G×X),
      (∀ n,(C n).map Prod.fst=η n) ∧ (∀ n,(C n).map Prod.snd=γ) ∧
      ∀ ε>0,Tendsto (fun n ↦
        (Measure.pi (fun _ : Fin (L n) ↦ C n)) {x | ∃ j : Fin (L n+1),
          let u := ginibreOrderedFinProduct (Prod.fst ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
          let v := ginibreOrderedFinProduct (E n ∘ Prod.snd ∘ x ∘ Fin.castLE (show j.val≤L n by omega))
          ε≤ginibreUnitaryChordalLength (u⁻¹*v)}) atTop (𝓝 0) := by
  intro G X E η γ
  obtain ⟨C,K,hK,h₁,h₂,hRate,hPrefix⟩ :=
    exists_crossoverCompactFreeHeatGaussianPrefixCoupling_rate k hk t ht hT L A hA hAL
  exact ⟨C,h₁,h₂,hPrefix⟩

end NHBandPoisson
