module

public import NHBandPoisson.RevisedOpenPositive
public import NHBandPoisson.RevisedOpenGaussian

/-! The common mass and forced-count measure in (C.5). The factors
(W−1)! from selecting the forced subsets are retained because the
original Gibbs prefactor already includes the block chart volume. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedOpen

variable {k n : ℕ} {z : ℂ} {r : ℝ}

abbrev Counts (k n : ℕ) := Fin (n+1) → Fin (k+1)
abbrev Coordinates (n : ℕ) := ℂ × (Fin n → ℝ)

def insertionPosition (l : Counts k n) (p : Coordinates n) : Position n :=
  (p.1,profileMass p.2,fun i ↦ (l i).val)

def forcedWeight (w : ℂ) (l : Counts k n) : ℝ :=
  ∏ i, ((k.factorial:ℝ)/((l i).val.factorial:ℝ)) *
    (3*(k+1:ℕ)*‖w‖^2:ℝ)^(l i).val * ((k+1-(l i).val).factorial:ℝ)

theorem forcedWeight_nonneg (w : ℂ) (l : Counts k n) : 0≤forcedWeight w l :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

def countDensity (l : Counts k n) (p : Coordinates n) :=
  commonWeight (k+1) p.1 p.2 * ENNReal.ofReal (forcedWeight p.1 l)

def chartBase (n : ℕ) (z : ℂ) (r : ℝ) : Measure (Coordinates n) :=
  (volume.restrict (ball z r)).prod volume

def areaScale (k n : ℕ) (r : ℝ) :=
  (ENNReal.ofReal ((((k+1)*(n+1):ℕ):ℝ)*(Real.pi*r^2)))⁻¹

def countMeasure (k n : ℕ) (z : ℂ) (r : ℝ) : Measure (Position n) :=
  (areaScale k n r * pinnedChartMassConstantWidth k n) •
    Measure.sum (fun l : Counts k n ↦
      ((chartBase n z r).withDensity (countDensity l)).map (insertionPosition l))

theorem measurable_profileMass : Measurable (profileMass (n:=n)) :=
  continuous_pinnedProfileMass.measurable.comp (measurePreserving_openPathCumulativeLog n).measurable

theorem measurable_insertionPosition (l : Counts k n) : Measurable (insertionPosition l) :=
  measurable_fst.prodMk ((measurable_profileMass.comp measurable_snd).prodMk measurable_const)

theorem measurable_commonWeight (W : ℕ) :
    Measurable (fun p : Coordinates n ↦ commonWeight W p.1 p.2) := by
  have hm : Measurable (fun p : Coordinates n ↦ normalization W (profileMass p.2)) := by
    unfold normalization
    exact measurable_const.mul (Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_profileMass.comp measurable_snd))
  have hQ : Measurable (fun p : Coordinates n ↦ openPathPotential (fun _ ↦ ‖p.1‖^2) p.2) := by
    unfold openPathPotential ratioEnergy openPathVertexRatio openPathVertexLeft openPathVertexRight
    apply Finset.measurable_sum
    intro j _
    have hL : Measurable (fun p : Coordinates n ↦
        ∑ e : Fin n, if e.succ=j then Real.exp (-p.2 e) else 0) := by
      refine Finset.measurable_sum _ fun e _ ↦ ?_
      split <;> fun_prop
    have hR : Measurable (fun p : Coordinates n ↦
        ∑ e : Fin n, if e.castSucc=j then Real.exp (p.2 e) else 0) := by
      refine Finset.measurable_sum _ fun e _ ↦ ?_
      split <;> fun_prop
    have hV := ((measurable_const (a := (1:ℝ))).add hL).add hR
    exact (Real.measurable_log.comp (hV.div_const 3)).add
      ((measurable_fst.norm.pow_const 2).mul ((measurable_const.div hV).sub measurable_const))
  unfold commonWeight openFullActionConstant
  fun_prop

theorem measurable_countDensity (l : Counts k n) : Measurable (countDensity l) := by
  apply (measurable_commonWeight _).mul
  unfold forcedWeight
  fun_prop

theorem countMeasure_ae {P : Position n → Prop} (hP : MeasurableSet {ω | P ω})
    (h : ∀ l : Counts k n, ∀ p : Coordinates n, p.1∈ball z r → P (insertionPosition l p)) :
    ∀ᵐ ω ∂countMeasure k n z r, P ω := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro l
  rw [ae_map_iff (measurable_insertionPosition l).aemeasurable hP,
    ae_withDensity_iff (measurable_countDensity l)]
  have hNear : ∀ᵐ p ∂chartBase n z r,p.1∈ball z r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball)
  exact hNear.mono fun p hp _ ↦ h l p hp

theorem countMeasure_near :
    ∀ᵐ ω ∂countMeasure k n z r,ω.1∈ball z r :=
  countMeasure_ae (measurable_fst measurableSet_ball) (fun _ _ hp ↦ hp)

theorem countMeasure_pos :
    ∀ᵐ ω ∂countMeasure k n z r,∀ i,0<ω.2.1 i := by
  apply countMeasure_ae
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd.fst)
  · exact fun _ _ _ ↦ profileMass_pos _


theorem countMeasure_integral {F : Position n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω,F ω ∂countMeasure k n z r)=
      (areaScale k n r * pinnedChartMassConstantWidth k n) *
        ∫⁻ w in ball z r, ∫⁻ y, ∑ l : Counts k n,
          countDensity l (w,y)*F (insertionPosition l (w,y)) := by
  let g (l : Counts k n) (p : Coordinates n) := countDensity l p*F (insertionPosition l p)
  have hg (l : Counts k n) : Measurable (g l) :=
    (measurable_countDensity l).mul (hF.comp (measurable_insertionPosition l))
  rw [countMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_sum_measure,tsum_fintype]
  congr 1
  have ht : Measurable (fun p ↦ ∑ l : Counts k n,g l p) :=
    Finset.measurable_fun_sum _ fun l _ ↦ hg l
  refine Eq.trans ?_ (lintegral_prod _ ht.aemeasurable)
  rw [lintegral_finsetSum _ fun l _ ↦ hg l]
  apply Finset.sum_congr rfl
  intro l _
  rw [lintegral_map hF (measurable_insertionPosition l),
    lintegral_withDensity_eq_lintegral_mul (chartBase n z r) (g:=fun p ↦ F (insertionPosition l p)) (measurable_countDensity l)
      (hF.comp (measurable_insertionPosition l))]
  rfl

def Expansion (k : ℕ) (f : ℂ → (Fin n → ℝ) → ℝ) (F : Position n → ℝ) : Prop :=
  ∀ w y, f w y=∑ l : Counts k n,forcedWeight w l*F (insertionPosition l (w,y))

theorem Expansion.lintegral {f : ℂ → (Fin n → ℝ) → ℝ} {F : Position n → ℝ}
    (he : Expansion k f F) (hF : Measurable F)
    (hpos : ∀ ω : Position n,(∀ i,0<ω.2.1 i) → 0≤F ω) :
    (∫⁻ ω,ENNReal.ofReal (F ω) ∂countMeasure k n z r)=areaScale k n r * gaussianDisk k n z r f := by
  rw [countMeasure_integral (F:=fun ω ↦ ENNReal.ofReal (F ω)) (ENNReal.measurable_ofReal.comp hF),gaussianDisk,mul_assoc]
  congr 2
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro y
  rw [he w y,ENNReal.ofReal_sum_of_nonneg
    (fun l _ ↦ mul_nonneg (forcedWeight_nonneg w l) (hpos _ (profileMass_pos _))),Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [ENNReal.ofReal_mul (forcedWeight_nonneg w l),countDensity,mul_assoc]

theorem Expansion.integral {f : ℂ → (Fin n → ℝ) → ℝ} {F : Position n → ℝ}
    (he : Expansion k f F) (hF : Measurable F)
    (hpos : ∀ ω : Position n,(∀ i,0<ω.2.1 i) → 0≤F ω)
    (hr : 0<r) (hfinite : gaussianDisk k n z r f ≠ ∞) :
    Integrable F (countMeasure k n z r) ∧ (∫ ω,F ω ∂countMeasure k n z r)=gaussianMean k n z r f := by
  have h₀ : ∀ᵐ ω ∂countMeasure k n z r,0≤F ω := countMeasure_pos.mono hpos
  have hi : Integrable F (countMeasure k n z r) := by
    refine ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h₀).mpr ?_⟩
    rw [he.lintegral hF hpos]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (by positivity)).ne').lt_top hfinite.lt_top
  refine ⟨hi,?_⟩
  have hh := he.lintegral (z:=z) (r:=r) hF hpos
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀] at hh
  rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae h₀),hh,areaScale,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),gaussianMean,
    div_eq_inv_mul]

end NHBandPoisson.RevisedOpen
