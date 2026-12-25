module

public import NHBandPoisson.CriticalRingWindowProfileMassVector
public import NHBandPoisson.RingPeriodicPathEvaluation

/-! At any moving location on the circle, the neighboring microscopic
mass increments share the same limiting profile multiplier. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "Path" => C(unitInterval, ℝ)
local notation "E" => EuclideanSpace ℝ ι

theorem tendsto_blockCoordinate_fixed_offset_circle
    (k : ℕ → ℕ) (hK : Tendsto k atTop atTop) (b : ∀ n, Fin (k n+1))
    {u : UnitAddCircle}
    (hb : Tendsto (fun n ↦ (blockCoordinate (b n) : UnitAddCircle)) atTop (𝓝 u)) (d : ℕ) :
    Tendsto (fun n ↦ (blockCoordinate (b n+Fin.ofNat (k n+1) d) : UnitAddCircle)) atTop (𝓝 u) := by
  have hLen : Tendsto (fun n ↦ k n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hRealLen : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hLen
  have hInv : Tendsto (fun n ↦ (d:ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hRealLen).const_mul (d:ℝ)
  have hOffset : Tendsto (fun n ↦ (blockCoordinate (Fin.ofNat (k n+1) d) : UnitAddCircle)) atTop (𝓝 0) := by
    have h := ((AddCircle.continuous_mk' (1:ℝ)).tendsto (0:ℝ)).comp hInv
    have h₀ : ((0:ℝ):UnitAddCircle) = 0 := by simp
    change Tendsto (fun n ↦ (((d:ℝ)/((k n+1:ℕ):ℝ)):UnitAddCircle)) atTop (𝓝 ((0:ℝ):UnitAddCircle)) at h
    rw [h₀] at h
    refine h.congr' ?_
    filter_upwards [hLen.eventually_gt_atTop d] with n hn
    have he : (Fin.ofNat (k n+1) d).val = d := Nat.mod_eq_of_lt hn
    unfold blockCoordinate
    rw [he]
  simpa only [coe_blockCoordinate_add,add_zero] using hb.add hOffset

set_option maxHeartbeats 10500000 in
theorem tendsto_ringWindowMassProfileMassEdgeVectorProbability_of_circleSiteLimit
    [DecidableEq ι]
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (d : ι → ℕ)
    {u : UnitAddCircle}
    (hb : Tendsto (fun n ↦ (blockCoordinate (b n) : UnitAddCircle)) atTop (𝓝 u))
    {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileMassEdgeVectorProbability (W := m n+2) (k n) (left n) (U n)
      (fun i ↦ b n+Fin.ofNat (k n+1) (d i))) atTop
        (𝓝 ((Q.prod (centeredMultivariateGaussianProbability (nearOriginRingMicroscopicCovariance d))).map
          (fun p ↦ (p.1,ringPeriodicPathEval p.1 u • p.2)))) := by
  have h := tendsto_ringWindowMassProfileLogEdgeVectorProbability_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b d hQ
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let c (n : ℕ) := Real.sqrt (W n)
  let j (n : ℕ) (i : ι) := b n+Fin.ofNat (k n+1) (d i)
  let s (n : ℕ) (i : ι) := (blockCoordinate (j n i) : UnitAddCircle)
  let F (n : ℕ) (p : Path × E) :=
    (p.1,WithLp.toLp 2 (fun i ↦ ringPeriodicPathEval p.1 (s n i)*scaledExpFirstDifference (c n) 1 (p.2 i)))
  let G (p : Path × E) := (p.1,ringPeriodicPathEval p.1 u • p.2)
  have hc : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hF (n : ℕ) : Continuous (F n) := by
    have hg : Continuous (scaledExpFirstDifference (c n) 1) := by unfold scaledExpFirstDifference; fun_prop
    exact continuous_fst.prodMk ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
      (continuous_pi fun i ↦ ((continuous_ringPeriodicPathEval_at (s n i)).comp continuous_fst).mul
        (hg.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd))))
  have hG : Continuous G := continuous_fst.prodMk
    (((continuous_ringPeriodicPathEval_at u).comp continuous_fst).smul continuous_snd)
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) {p : ℕ → Path × E} {q : Path × E}
      (hp : Tendsto p atTop (𝓝 q)) : Tendsto (fun n ↦ F (ψ n) (p n)) atTop (𝓝 (G q)) := by
    have hf := (continuous_fst.tendsto q).comp hp
    have hz := (continuous_snd.tendsto q).comp hp
    refine hf.prodMk_nhds ?_
    have hCoord (i : ι) : Tendsto (fun n ↦ ringPeriodicPathEval (p n).1 (s (ψ n) i)*
        scaledExpFirstDifference (c (ψ n)) 1 ((p n).2 i)) atTop (𝓝 (ringPeriodicPathEval q.1 u*q.2 i)) := by
      have hS := (tendsto_blockCoordinate_fixed_offset_circle k hK b hb (d i)).comp hψ
      have hP := tendsto_ringPeriodicPathEval hf hS
      have hZi := ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).tendsto q.2).comp hz
      exact hP.mul (tendsto_scaledExpFirstDifference_one_of_tendsto_atTop (hc.comp hψ) hZi)
    exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hCoord)
  have hT := tendsto_probabilityMeasure_map_of_varying_readout h F (fun n ↦ (hF n).measurable) G hG hSeq
  refine hT.congr fun n ↦ ?_
  rw [ringWindowMassProfileMassEdgeVectorProbability_eq_map
    (show 0 < m n+2 by omega) (k n) (left n) (U n) (j n)]
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  let A (f : Path) := (f,ringPathScaledLogEdgeVector (k n) (W n) (j n) f)
  let B := ringProfileMassVectorReadout (fun i ↦ quadraticRingSiteTime (j n i)) (scaledExpFirstDifference (c n) 1)
  have hA : Measurable A := measurable_id.prodMk (measurable_ringPathScaledLogEdgeVector _ _ _)
  have hEF : Continuous (scaledExpFirstDifference (c n) 1) := by unfold scaledExpFirstDifference; fun_prop
  have hB : Measurable B := (continuous_ringProfileMassVectorReadout _ hEF).measurable
  change (μ.map A).map (F n) = (μ.map A).map B
  rw [Measure.map_map (hF n).measurable hA,Measure.map_map hB hA]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := m n+2) (k n) (left n) (U n)] with f hf
  refine Prod.ext (by rfl) ?_
  ext i
  change ringPeriodicPathEval f (s n i)*_ = f (quadraticRingSiteTime (j n i))*_
  rw [ringPeriodicPathEval_at_site hf]

end NHBandPoisson
