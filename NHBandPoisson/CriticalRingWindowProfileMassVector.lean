module

public import NHBandPoisson.CriticalRingWindowProfileLogVector
public import NHBandPoisson.CriticalRingWindowMicroscopicMassTangent

/-! The physical mass increments are the microscopic Gaussian vector
scaled coordinatewise by the limiting profile at the edge locations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι]

local notation "Path" => C(unitInterval, ℝ)
local notation "E" => EuclideanSpace ℝ ι

def ringPathScaledMassEdgeVector (k : ℕ) (W : ℝ) (j : ι → Fin (k+1)) (f : Path) : E :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt W*
    (f (quadraticRingSiteTime (finRotate (k+1) (j i)))-f (quadraticRingSiteTime (j i))))

omit [Fintype ι] in
theorem continuous_ringPathScaledMassEdgeVector (k : ℕ) (W : ℝ) (j : ι → Fin (k+1)) :
    Continuous (ringPathScaledMassEdgeVector k W j) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦
    ((continuous_eval_const (quadraticRingSiteTime (finRotate (k+1) (j i)))).sub
      (continuous_eval_const (quadraticRingSiteTime (j i)))).const_mul _)

def ringProfileMassVectorReadout (t : ι → unitInterval) (g : ℝ → ℝ) (p : Path × E) : Path × E :=
  (p.1,WithLp.toLp 2 (fun i ↦ p.1 (t i)*g (p.2 i)))

omit [Fintype ι] in
theorem continuous_ringProfileMassVectorReadout (t : ι → unitInterval) {g : ℝ → ℝ}
    (hg : Continuous g) : Continuous (ringProfileMassVectorReadout t g) :=
  continuous_fst.prodMk ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦
    ((continuous_eval_const (t i)).comp continuous_fst).mul
      (hg.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd))))

def ringWindowMassProfileMassEdgeVectorProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    (j : ι → Fin (k+1)) : ProbabilityMeasure (Path × E) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringPathScaledMassEdgeVector k (W:ℝ) j f))

theorem ringWindowMassProfileMassEdgeVectorProbability_eq_map
    {W : ℕ} (hW : 0 < W) (k : ℕ) (left : Bool) (U : Set ℂ) (j : ι → Fin (k+1)) :
    ringWindowMassProfileMassEdgeVectorProbability (W := W) k left U j =
      (ringWindowMassProfileLogEdgeVectorProbability (W := W) k left U j).map
        (ringProfileMassVectorReadout (fun i ↦ quadraticRingSiteTime (j i))
          (scaledExpFirstDifference (Real.sqrt (W:ℝ)) 1)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (ringWindowScaledMassProbability (W := W) k left U : Measure Path)
  let c := Real.sqrt (W:ℝ)
  let X (f : Path) := (f,ringPathScaledMassEdgeVector k (W:ℝ) j f)
  let Y (f : Path) := (f,ringPathScaledLogEdgeVector k (W:ℝ) j f)
  let F := ringProfileMassVectorReadout (fun i ↦ quadraticRingSiteTime (j i)) (scaledExpFirstDifference c 1)
  have hY : Measurable Y := measurable_id.prodMk (measurable_ringPathScaledLogEdgeVector _ _ _)
  have hg : Continuous (scaledExpFirstDifference c 1) := by unfold scaledExpFirstDifference; fun_prop
  have hF : Measurable F := (continuous_ringProfileMassVectorReadout _ hg).measurable
  change μ.map X = (μ.map Y).map F
  rw [Measure.map_map hF hY]
  have hPos : ∀ᵐ f ∂μ, ∀ a : Fin (k+1), 0 < f (quadraticRingSiteTime a) :=
    ae_all_iff.mpr fun a ↦ ae_ringWindowScaledMassProbability_eval_pos k left U (quadraticRingSiteTime a)
  apply Measure.map_congr
  filter_upwards [hPos] with f hf
  refine Prod.ext (by rfl) ?_
  ext i
  change c*(f (quadraticRingSiteTime (finRotate (k+1) (j i)))-f (quadraticRingSiteTime (j i))) =
    f (quadraticRingSiteTime (j i))*scaledExpFirstDifference c 1
      (c*(Real.log (f (quadraticRingSiteTime (finRotate (k+1) (j i))))-
        Real.log (f (quadraticRingSiteTime (j i)))))
  exact (mass_mul_scaledExpFirstDifference_log_sub (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hW))
    (hf (j i)) (hf (finRotate (k+1) (j i)))).symm

set_option maxHeartbeats 10500000 in
theorem tendsto_ringWindowMassProfileMassEdgeVectorProbability_of_profileLimit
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
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (d : ι → ℕ) (t : ι → unitInterval)
    (hSite : ∀ i, Tendsto (fun n ↦ quadraticRingSiteTime (b n+Fin.ofNat (k n+1) (d i))) atTop (𝓝 (t i)))
    {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassProfileMassEdgeVectorProbability (W := m n+2) (k n) (left n) (U n)
      (fun i ↦ b n+Fin.ofNat (k n+1) (d i))) atTop
        (𝓝 ((Q.prod (centeredMultivariateGaussianProbability (nearOriginRingMicroscopicCovariance d))).map
          (ringProfileMassVectorReadout t id))) := by
  have h := tendsto_ringWindowMassProfileLogEdgeVectorProbability_of_profileLimit
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b d hQ
  let c (n : ℕ) := Real.sqrt ((m n+2:ℕ):ℝ)
  let j (n : ℕ) (i : ι) := b n+Fin.ofNat (k n+1) (d i)
  let tₙ (n : ℕ) (i : ι) := quadraticRingSiteTime (j n i)
  let F (n : ℕ) := ringProfileMassVectorReadout (tₙ n) (scaledExpFirstDifference (c n) 1)
  have hc : Tendsto c atTop atTop := Real.tendsto_sqrt_atTop.comp hWidth
  have hF (n : ℕ) : Continuous (F n) := by
    apply continuous_ringProfileMassVectorReadout
    unfold scaledExpFirstDifference
    fun_prop
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) {p : ℕ → Path × E} {q : Path × E}
      (hp : Tendsto p atTop (𝓝 q)) :
      Tendsto (fun n ↦ F (ψ n) (p n)) atTop (𝓝 (ringProfileMassVectorReadout t id q)) := by
    have hf := continuous_fst.continuousAt.tendsto.comp hp
    have hz := continuous_snd.continuousAt.tendsto.comp hp
    refine hf.prodMk_nhds ?_
    have hCoord (i : ι) : Tendsto (fun n ↦ (p n).1 (tₙ (ψ n) i)*
        scaledExpFirstDifference (c (ψ n)) 1 ((p n).2 i)) atTop (𝓝 (q.1 (t i)*q.2 i)) := by
      have hSite' := (hSite i).comp hψ
      have hVal := continuous_eval.continuousAt.tendsto.comp (hf.prodMk_nhds hSite')
      have hZi := ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).tendsto q.2).comp hz
      exact hVal.mul (tendsto_scaledExpFirstDifference_one_of_tendsto_atTop (hc.comp hψ) hZi)
    exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hCoord)
  have hT := tendsto_probabilityMeasure_map_of_varying_readout h F (fun n ↦ (hF n).measurable)
    _ (continuous_ringProfileMassVectorReadout t continuous_id) hSeq
  exact hT.congr fun n ↦ (ringWindowMassProfileMassEdgeVectorProbability_eq_map
    (show 0 < m n+2 by omega) (k n) (left n) (U n) (j n)).symm

end NHBandPoisson
