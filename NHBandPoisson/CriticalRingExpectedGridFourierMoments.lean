module

public import NHBandPoisson.RingDiscreteMassFourier

/-! Every continuous test of finitely many discrete Fourier modes
has convergent expected eigenpair sums along a profile subsequence. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem ae_ringWindowPhysicalMassFourierFamily_mem_unitPolydisk
    (W L : ℕ) [NeZero L] (left : Bool) (U : Set ℂ) {I : Type*} [Fintype I] (j : I → ℤ) :
    ∀ᵐ x ∂((ringWindowPhysicalBlockMassProbability W L left U).map
      (blockMassVectorFourierFamily j) : Measure (I → ℂ)), ∀ i, ‖x i‖ ≤ 1 := by
  have hM : Measurable (blockMassVectorFourierFamily (L := L) j) :=
    (continuous_pi fun i ↦ continuous_blockMassVectorFourierCoordinate (j i)).measurable
  rw [ProbabilityMeasure.toMeasure_map]
  refine ae_all_iff.mpr fun i ↦ ?_
  have hS : MeasurableSet {x : I → ℂ | ‖x i‖ ≤ 1} :=
    measurableSet_le (continuous_apply i).norm.measurable measurable_const
  exact (ae_map_iff hM.aemeasurable hS).mpr
    (ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one W L left U (j i))

theorem tendsto_integral_ringWindowPhysicalMassFourierFamily_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) {I : Type*} [Fintype I] (j : I → ℤ)
    {G : (I → ℂ) → ℝ} (hG : Continuous G) :
    Tendsto (fun n ↦ ∫ x, G (blockMassVectorFourierFamily j x)
      ∂(ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n) : Measure (Fin (k n+1) → ℝ)))
      atTop (𝓝 (∫ f, G (circleMassFourierFamily j f)
        ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))) := by
  let P (n : ℕ) := ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n)
  let F (n : ℕ) := blockMassVectorFourierFamily (L := k n+1) j
  let S := R.map ringPeriodicPath
  let Z := circleMassFourierFamily j
  have hM (n : ℕ) : Measurable (F n) :=
    (continuous_pi fun i ↦ continuous_blockMassVectorFourierCoordinate (j i)).measurable
  have hZ : Measurable Z := (continuous_pi fun i ↦ continuous_circleMassFourierCoordinate (j i)).measurable
  let K : Set (I → ℂ) := univ.pi (fun _ ↦ Metric.closedBall 0 1)
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  have hP (n : ℕ) : ∀ᵐ x ∂((P n).map (F n) : Measure (I → ℂ)), x ∈ K := by
    let : NeZero (k n+1) := ⟨Nat.succ_ne_zero _⟩
    filter_upwards [ae_ringWindowPhysicalMassFourierFamily_mem_unitPolydisk
      (m n+2) (k n+1) left (U n) j] with x hx
    simpa only [K,Set.mem_pi,mem_univ,Metric.mem_closedBall,dist_zero_right,true_implies] using hx
  have hLaw : Tendsto (fun n ↦ (P n).map (F n)) atTop (𝓝 (S.map Z)) :=
    tendsto_ringWindowPhysicalMassFourierFamily_of_weakLimit m k hk hK left U hU hBulk hCount hWeak j
  have hS : ∀ᵐ x ∂(S.map Z : Measure (I → ℂ)), x ∈ K :=
    ae_mem_closed_of_tendsto_probabilityMeasure hKc.isClosed hLaw hP
  obtain ⟨C,hC⟩ := hKc.exists_bound_of_continuousOn hG.continuousOn
  let B := max 0 C
  let g (x : I → ℂ) := max (-B) (min B (G x))
  have hb : 0 ≤ B := le_max_left _ _
  have hg : Continuous g := continuous_const.max (continuous_const.min hG)
  let gB : BoundedContinuousFunction (I → ℂ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg B fun x ↦ by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith only [hb]) (min_le_left _ _)⟩
  have hgG (x : I → ℂ) (hx : x ∈ K) : g x = G x := by
    have h := (abs_le.mp ((hC x hx).trans (le_max_right 0 C)))
    exact (congrArg (max (-B)) (min_eq_right h.2)).trans (max_eq_right h.1)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaw gB
  have hQ : (∫ x, gB x ∂(S.map Z : Measure (I → ℂ))) = ∫ f, G (Z f) ∂(S : Measure C(UnitAddCircle, ℝ)) := by
    calc
      _ = ∫ x, G x ∂(S.map Z : Measure (I → ℂ)) :=
        integral_congr_ae (hS.mono hgG)
      _ = _ := by rw [ProbabilityMeasure.toMeasure_map,integral_map hZ.aemeasurable hG.aestronglyMeasurable]
  rw [hQ] at h
  refine h.congr fun n ↦ ?_
  calc
    _ = ∫ x, G x ∂((P n).map (F n) : Measure (I → ℂ)) :=
      integral_congr_ae ((hP n).mono hgG)
    _ = _ := by rw [ProbabilityMeasure.toMeasure_map,integral_map (hM n).aemeasurable hG.aestronglyMeasurable]

theorem tendsto_expected_ringWindowPhysicalMassFourierFamily_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (hCount : Tendsto (fun n ↦ (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) atTop (𝓝 τ))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) {I : Type*} [Fintype I] (j : I → ℤ)
    {G : (I → ℂ) → ℝ} (hG : Continuous G) :
    Tendsto (fun n ↦ ∫ p in U n ×ˢ univ, G (blockMassVectorFourierFamily j (scaledPhysicalBlockMass p.2))
      ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left)
      atTop (𝓝 (τ*∫ f, G (circleMassFourierFamily j f)
        ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))) := by
  have h := tendsto_integral_ringWindowPhysicalMassFourierFamily_of_weakLimit m k hk hK left
    U hU hBulk (hCount.eventually (Ioi_mem_nhds hτ)) hWeak j hG
  refine (hCount.mul h).congr fun n ↦ ?_
  exact (integral_ringWindowMark_eq_mass_mul 0 left (hU n) (measurable_scaledPhysicalBlockMass _ _)
    (hG.measurable.comp (continuous_pi fun i ↦ continuous_blockMassVectorFourierCoordinate (j i)).measurable)).symm

theorem tendsto_expected_ringWindowPhysicalMassFourierPower_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (hCount : Tendsto (fun n ↦ (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n)) atTop (𝓝 τ))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (j : ℤ) (a : ℕ) :
    Tendsto (fun n ↦ ∫ p in U n ×ˢ univ, ‖blockMassVectorFourierCoordinate j (scaledPhysicalBlockMass p.2)‖^a
      ∂orientedRingEigenpairCountingMeasure (m n+2) (k n+1) left)
      atTop (𝓝 (τ*∫ f, ‖circleMassFourierCoordinate j f‖^a
        ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))) :=
  tendsto_expected_ringWindowPhysicalMassFourierFamily_of_weakLimit m k hk hK left U hU hBulk
    hτ hCount hWeak (fun _ : Unit ↦ j) ((continuous_apply ()).norm.pow a)

end NHBandPoisson
