module

public import NHBandPoisson.CrossoverOutsideShearCoordinate
public import NHBandPoisson.CrossoverFrameOtherFrozenDriverLaw
public import NHBandPoisson.CrossoverCoupledFramePairMoments

/-! A coordinate outside the current row remains square integrable
when the current driver is factored out of the full coupling. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder ENNReal

namespace NHBandPoisson

local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "F[" k "," n "]" => Fin n → X[k]
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

def crossoverOutsideShearCoordinate {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (i : Fin (n + 1)) (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2)
    (p : CrossoverFrameOtherDrivers n k m) : ℝ :=
  s * crossoverComplexRealPart d (crossoverFrameComplexComponent
    (crossoverFrameCubicOutsideDriverReadout K ((crossoverFrameCurrentShearSplit n k m).symm (p, 0)) i) a)

theorem measurable_crossoverFrameCubicOutsideDriverReadout {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    Measurable (fun p : P[n,k+1+m] ↦ crossoverFrameCubicOutsideDriverReadout K p i) := by
  let h := k + 1 + m
  have hx : Measurable (fun q : U[h,n] ↦ ginibreFrameCloseCoordinates q.1 i) :=
    ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst
  have hy : Measurable (fun q : U[h,n] ↦ q.2 i) := (measurable_pi_apply i).comp measurable_snd
  exact (measurable_crossoverFrameCubicOutsideShearRow (k := h) k).comp
    ((hx.prodMk hy).comp (measurable_crossoverHierarchicalFrameDriverReadout K h))

theorem measurable_crossoverOutsideShearCoordinate {n k m : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s : ℝ)
    (i : Fin (n + 1)) (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2) :
    Measurable (crossoverOutsideShearCoordinate (n := n) (k := k) (m := m) K s i a d) := by
  have hMap : Measurable (fun p : CrossoverFrameOtherDrivers n k m ↦
      (crossoverFrameCurrentShearSplit n k m).symm (p, 0)) :=
    (crossoverFrameCurrentShearSplit n k m).symm.measurable.comp (measurable_id.prodMk measurable_const)
  exact ((measurable_crossoverComplexRealPart d).comp
    ((measurable_crossoverFrameComplexComponent a).comp
      ((measurable_crossoverFrameCubicOutsideDriverReadout K i).comp hMap))).const_mul _

set_option maxHeartbeats 12500000 in
theorem exists_integral_sq_crossoverOutsideShearCoordinate_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k m : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {q W : ℝ}, 0 ≤ q → q ≤ 1 - δ → 0 < W →
        ∀ (i : Fin (n + 1)) (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2),
        let K := ginibreCyclicComplexRowCovariance n q W
        let H := crossoverOutsideShearCoordinate (n := n) (k := k) (m := m) K (Real.sqrt W) i a d
        let θ := crossoverFrameOtherDriverLaw n k q W m
        MemLp H 2 θ ∧ (∫ p, (H p) ^ 2 ∂θ) ≤ U := by
  let h := k + 1 + m
  obtain ⟨C, hC, hClosed⟩ := exists_lintegral_crossoverHierarchicalFrameSitePowerSum_le hδ hδ' h 2
  obtain ⟨D, hD, hFree⟩ := exists_lintegral_crossoverUnrestrictedFrameSitePowerSum_le hδ hδ' h 2
  refine ⟨(C + D).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro n hn q W hq hBulk hW i a d K H θ
  let s := Real.sqrt W
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let ν := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
  let μ := crossoverHierarchicalFrameDriverLaw n q W h
  let σ := crossoverHierarchicalFrameCoupling n q W h
  let R := crossoverHierarchicalFrameDriverReadout K h
  let S := crossoverFrameCurrentShearSplit n k m
  let _ : IsProbabilityMeasure ν := by unfold ν gaussianProperComplex; infer_instance
  have hS : MeasurePreserving S μ (θ.prod ν) := measurePreserving_crossoverFrameCurrentShearSplit n k q W m
  have hR : MeasurePreserving R μ σ :=
    ⟨measurable_crossoverHierarchicalFrameDriverReadout K h, map_crossoverHierarchicalFrameDriverReadout n q W hK h⟩
  have hH : Measurable H := measurable_crossoverOutsideShearCoordinate K s i a d
  let Q (v : U[h,n]) := s * crossoverComplexRealPart d (crossoverFrameComplexComponent
    (crossoverFrameCubicOutsideShearRow k (ginibreFrameCloseCoordinates v.1 i) (v.2 i)) a)
  let Qsq (v : U[h,n]) := ENNReal.ofReal ((Q v) ^ 2)
  let L (v : U[h,n]) := ENNReal.ofReal (crossoverFrameSitePowerSum s 2 (ginibreFrameCloseCoordinates v.1 i))
  let N (v : U[h,n]) := ENNReal.ofReal (crossoverFrameSitePowerSum s 2 (v.2 i))
  have hX : Measurable (fun v : U[h,n] ↦ ginibreFrameCloseCoordinates v.1 i) :=
    ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst
  have hY : Measurable (fun v : U[h,n] ↦ v.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hL : Measurable L := ((measurable_crossoverFrameSitePowerSum s 2).comp hX).ennreal_ofReal
  have hN : Measurable N := ((measurable_crossoverFrameSitePowerSum s 2).comp hY).ennreal_ofReal
  have hQ : Measurable Q := ((measurable_crossoverComplexRealPart d).comp
    ((measurable_crossoverFrameComplexComponent a).comp
      ((measurable_crossoverFrameCubicOutsideShearRow k).comp (hX.prodMk hY)))).const_mul _
  have hQs : Measurable Qsq := (hQ.pow_const 2).ennreal_ofReal
  have hLaw : (∫⁻ p, ENNReal.ofReal ((H p) ^ 2) ∂θ) = ∫⁻ v, Qsq v ∂σ := by
    let E (p : CrossoverFrameOtherDrivers n k m) := ENNReal.ofReal ((H p) ^ 2)
    have hE : Measurable E := (hH.pow_const 2).ennreal_ofReal
    calc
      _ = ∫⁻ p : CrossoverFrameOtherDrivers n k m × D[k,n], E p.1 ∂θ.prod ν :=
        (measurePreserving_fst (μ := θ) (ν := ν)).lintegral_comp hE |>.symm
      _ = ∫⁻ p : CrossoverFrameOtherDrivers n k m × D[k,n], Qsq (R (S.symm p)) ∂θ.prod ν := by
        apply lintegral_congr
        intro p
        have hh := crossoverFrameCubicOutsideDriverReadout_split_eq k K m p.1 0 p.2 i
        change ENNReal.ofReal ((H p.1) ^ 2) = Qsq (R (S.symm p))
        exact congrArg (fun y : X[h] ↦ ENNReal.ofReal ((s * crossoverComplexRealPart d
          (crossoverFrameComplexComponent y a)) ^ 2)) hh
      _ = ∫⁻ v, Qsq v ∂σ := (hR.comp (hS.symm S)).lintegral_comp hQs
  have hIntL : (∫⁻ v, L v ∂σ) ≤ C := by
    let G (x : F[h,n]) := ENNReal.ofReal (crossoverFrameSitePowerSum s 2 (ginibreFrameCloseCoordinates x i))
    have hG : Measurable G := ((measurable_crossoverFrameSitePowerSum s 2).comp
      ((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates)).ennreal_ofReal
    change (∫⁻ v, G v.1 ∂σ) ≤ _
    rw [← lintegral_map hG measurable_fst, show σ.map Prod.fst = _ from
      map_fst_crossoverHierarchicalFrameCoupling n q W hK h]
    exact hClosed n hq hBulk hW i
  have hIntN : (∫⁻ v, N v ∂σ) ≤ D := hFree hn hq hBulk hW i
  have hInt : (∫⁻ p, ENNReal.ofReal ((H p) ^ 2) ∂θ) ≤ C + D := by
    rw [hLaw]
    calc
      _ ≤ ∫⁻ v, L v + N v ∂σ := by
        apply lintegral_mono
        intro v
        change Qsq v ≤ L v + N v
        unfold L N Qsq Q
        rw [← ENNReal.ofReal_add (crossoverFrameSitePowerSum_nonneg _ _ _)
          (crossoverFrameSitePowerSum_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal (sq_crossoverOutsideShearCoordinate_le k
          (ginibreFrameCloseCoordinates v.1 i) (v.2 i) s a d)
      _ ≤ _ := by rw [lintegral_add_left hL]; exact add_le_add hIntL hIntN
  have hSq := integrable_nonneg_le_toReal_of_lintegral_ofReal_le (hH.pow_const 2)
    (fun p ↦ sq_nonneg (H p)) (ENNReal.add_ne_top.mpr ⟨hC, hD⟩) hInt
  exact ⟨(memLp_two_iff_integrable_sq hH.aestronglyMeasurable).mpr hSq.1, hSq.2⟩

end NHBandPoisson
