module

public import NHBandPoisson.CrossoverCompactHeatChartWeight

/-! The compact heat step restricted to a small exponential chart
is the pushforward of an exact density against the standard Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 8300000 in
theorem exists_lintegral_crossoverCompactHeatStep_eq_gaussian_chart (k : ℕ) :
    ∃ ε₀>0,∀ ε≤ε₀,∀ t>0,
      let A := {x : Fin k×Fin k→ℝ | t*(∑ p,x p^2)<ε}
      let e := ginibreHermitianCoordinateExp ∘ crossoverCompactHeatCoordinates t
      let η := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      MeasurableSet (e '' A) ∧ InjOn e A ∧
      ∀ f : ComplexUnitary (Fin k)→ℝ≥0∞, Measurable f →
        (∫⁻ u in e '' A,f u ∂η) =
          ∫⁻ x in A,ENNReal.ofReal (crossoverCompactHeatGaussianDensity t x)*f (e x) ∂γ := by
  obtain ⟨r,hr,hInj,hρ,hIm,hFin,hMap⟩ := exists_ginibreLocalExponentialDensity k
  refine ⟨r^2,sq_pos_of_pos hr,?_⟩
  intro ε hε t ht A e η γ
  let V := Fin k×Fin k→ℝ
  let U := ComplexUnitary (Fin k)
  let Z := crossoverCompactHeatCoordinates (k:=k) t
  let E := @ginibreHermitianCoordinateExp k
  let B := Metric.ball (0:V) r
  let ρ := @ginibreLocalExponentialDensity k r
  let S := Z '' A
  let H := complexUnitaryHaar (Fin k)
  let K := ginibreSpectralHeatKernel k t
  have hZc : Continuous Z := continuous_crossoverCompactHeatCoordinates t
  have hZ : Function.Injective Z := (bijective_crossoverCompactHeatCoordinates ht).1
  have hE : Continuous E := continuous_ginibreHermitianCoordinateExp
  have hAM : MeasurableSet A := by
    change MeasurableSet {x : V | t*(∑ p,x p^2)<ε}
    exact measurableSet_lt
      ((continuous_const.mul (continuous_finsetSum _ (fun p _ ↦ (continuous_apply p).pow 2))).measurable)
      measurable_const
  have hSub : S⊆B := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_ball,dist_zero_right]
    have hx' : t*(∑ p,x p^2)<r^2 := (show t*(∑ p,x p^2)<ε from hx).trans_le hε
    have hN : ‖Z x‖^2≤t*(∑ p,x p^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg (Z x)) (norm_crossoverCompactHeatCoordinates_le t x) 2
      rwa [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (Finset.sum_nonneg fun p _ ↦ sq_nonneg (x p))] at h
    by_contra! h
    exact hx'.not_ge ((pow_le_pow_left₀ hr.le h 2).trans hN)
  have hSM : MeasurableSet S := hAM.image_of_continuousOn_injOn hZc.continuousOn hZ.injOn
  have hSIM : MeasurableSet (E '' S) :=
    hSM.image_of_continuousOn_injOn hE.continuousOn (hInj.mono hSub)
  have hImage : e '' A=E '' S := (Set.image_image E Z A).symm
  refine ⟨hImage ▸ hSIM,?_ ,?_⟩
  · intro x hx y hy he
    exact hZ (hInj (hSub ⟨x,hx,rfl⟩) (hSub ⟨y,hy,rfl⟩) he)
  intro f hf
  let Q (u : U) := K u*f u
  let F : U→ℝ≥0∞ := (E '' S).indicator Q
  let G (y : V) := ρ y*F (E y)
  let J := ∏ p : Fin k×Fin k,crossoverCompactFrobeniusWeight p*Real.sqrt t
  have hK : Measurable K := measurable_ginibreSpectralHeatKernel k t
  have hQ : Measurable Q := hK.mul hf
  have hF : Measurable F := hQ.indicator hSIM
  have hG : Measurable G := hρ.mul (hF.comp hE.measurable)
  have hHaar : (∫⁻ u in E '' S,Q u ∂H) = ∫⁻ y,G y := by
    have hI : (∫⁻ u,F u ∂H.restrict (E '' B)) = ∫⁻ u in E '' S,Q u ∂H := by
      unfold F
      rw [lintegral_indicator hSIM,Measure.restrict_restrict hSIM,
        Set.inter_eq_left.mpr (Set.image_mono hSub)]
    rw [← hI]
    change _ = ∫⁻ y,ρ y*F (E y)
    have hm := lintegral_map hF hE.measurable (μ := (volume : Measure V).withDensity ρ)
    change (∫⁻ u,F u ∂(Measure.map E (volume.withDensity ρ)))=_ at hm
    rw [hMap] at hm
    exact hm.trans (lintegral_withDensity_eq_lintegral_mul _ hρ (hF.comp hE.measurable))
  have hDensity (x : V) : ENNReal.ofReal J*G (Z x) =
      A.indicator (fun x ↦
        (ginibreStandardGaussianFactor^(k*k)*ENNReal.ofReal (Real.exp (- (∑ p,x p^2)/2)))*
          (ENNReal.ofReal (crossoverCompactHeatGaussianDensity t x)*f (e x))) x := by
    by_cases hx : x∈A
    · have hIn : Z x∈S := ⟨x,hx,rfl⟩
      have hIn' : E (Z x)∈E '' S := ⟨Z x,hIn,rfl⟩
      have hρ' : ρ (Z x)=ginibreNormalizedExponentialDensity (Z x) :=
        indicator_of_mem (hSub hIn) _
      have hF' : F (E (Z x))=Q (E (Z x)) := indicator_of_mem hIn' _
      have hw := crossoverCompactHeatChartDensity_eq t ht x
      rw [indicator_of_mem hx]
      dsimp only [G]
      rw [hρ',hF']
      unfold Q
      rw [← mul_assoc (ginibreNormalizedExponentialDensity (Z x)),← mul_assoc,hw,mul_assoc]
      rfl
    · rw [indicator_of_notMem hx]
      by_cases hz : Z x∈B
      · have hOut : E (Z x)∉E '' S := by
          rintro ⟨_,⟨y,hy,rfl⟩,he⟩
          exact hx (hZ (hInj (hSub ⟨y,hy,rfl⟩) hz he) ▸ hy)
        have hF' : F (E (Z x))=0 := indicator_of_notMem hOut _
        simp only [G,hF',mul_zero]
      · have hZero : ρ (Z x)=0 := indicator_of_notMem hz _
        simp only [G,hZero,zero_mul,mul_zero]
  have hγ : Measurable (fun x : V ↦ ginibreStandardGaussianFactor^(k*k)*
      ENNReal.ofReal (Real.exp (- (∑ p,x p^2)/2))) := by
    refine measurable_const.mul ((?_: Continuous (fun x : V ↦ Real.exp (- (∑ p,x p^2)/2))).measurable.ennreal_ofReal)
    fun_prop
  rw [hImage]
  change (∫⁻ u in E '' S,f u ∂H.withDensity K)=_
  rw [restrict_withDensity hSIM,lintegral_withDensity_eq_lintegral_mul _ hK hf]
  change (∫⁻ u in E '' S,Q u ∂H)=_
  rw [hHaar]
  have hGZ : Measurable (fun x : V ↦ G (Z x)) := hG.comp hZc.measurable
  rw [lintegral_crossoverCompactHeatCoordinates ht G hG]
  change ENNReal.ofReal J*(∫⁻ x : V,G (Z x))=_
  rw [← lintegral_const_mul _ hGZ]
  simp_rw [hDensity]
  dsimp only [γ]
  rw [lintegral_indicator hAM,ginibreStandardGaussianPi_eq_density,
    Fintype.card_prod,Fintype.card_fin,restrict_withDensity hAM]
  exact (lintegral_withDensity_eq_lintegral_mul_non_measurable _ hγ
    (Filter.Eventually.of_forall fun x ↦ ENNReal.mul_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
    (fun x ↦ ENNReal.ofReal (crossoverCompactHeatGaussianDensity t x)*f (e x))).symm

end NHBandPoisson
