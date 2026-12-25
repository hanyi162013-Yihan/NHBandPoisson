module

public import ExpandedMovingProcess

/-! Section 7.3. A subsequence argument for the physical scale. The
infinite-volume density need not converge along the original sequence.
Its uniform upper and lower bounds place all subsequential intensities
in a compact interval away from zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ}

/-- Reduce a uniform estimate on all admissible site counts to the
case in which the physical intensity has a positive limit. -/
theorem expanded_moving_site_lift (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {P : ℕ → ℕ → ℂ → Prop}
    (hs : ∀ w m : ℕ → ℕ, (∀ n, 1 ≤ w n) → (∀ n, 1 ≤ m n) →
      Tendsto (fun n ↦ (w n:ℝ) / Real.sqrt ((w n*m n:ℕ):ℝ)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ p : Ioi (0:ℝ),
      Tendsto (fun n ↦ bulkMeanDensityLimit (w n) (z n)) atTop (𝓝 (p:ℝ)) →
      ∀ᶠ n in atTop, P (w n) (w n*m n) (z n)) :
    ∀ᶠ i in l, ∀ z ∈ bulk δ, P (W i) (N i) z := by
  obtain ⟨c,hc,hl⟩ := expandedBulkDensity_lower hδ hδ'
  obtain ⟨C,_,hu⟩ := expandedBulkDensity_upper hδ hδ'
  refine expanded_poisson_site_lift hN hw h (G:=False) False.elim ?_
  intro w m hw₁ hm hr _ z hz
  by_contra hbad
  obtain ⟨φ,hφ,hφ'⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  let ρ n := bulkMeanDensityLimit (w (φ n)) (z (φ n))
  have hρ (n) : ρ n ∈ Icc c C :=
    ⟨hl _ (hw₁ _) _ (hz _),hu _ (hw₁ _) _ (hz _)⟩
  obtain ⟨p,hp,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hρ
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := hφ.comp hψ.tendsto_atTop
  have h' := hs (w ∘ σ) (m ∘ σ) (fun _ ↦ hw₁ _) (fun _ ↦ hm _) (hr.comp hσ)
    (z ∘ σ) (fun _ ↦ hz _) ⟨p,hc.trans_le hp.1⟩ hlim
  obtain ⟨n,hn⟩ := h'.exists
  exact hφ' (ψ n) hn

theorem expanded_moving_positive (hδ : 0 < δ) (hδ' : δ < 1)
    {w : ℕ} (hw : 1 ≤ w) {z : ℂ} (hz : z ∈ bulk δ) :
    0 < bulkMeanDensityLimit w z := by
  obtain ⟨c,hc,hl⟩ := expandedBulkDensity_lower hδ hδ'
  exact hc.trans_le (hl w hw z hz)

/-- Physical-scale point process convergence at an arbitrary limiting
density along any filter of admissible sizes. -/
theorem expanded_moving_site_process (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ bulk δ) (p : Ioi (0:ℝ))
    (hp : Tendsto (fun i ↦ bulkMeanDensityLimit (W i) (z i)) l (𝓝 (p:ℝ))) :
    Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W i) (N i / W i)) (Real.sqrt (N i:ℝ)) (z i))
      l (𝓝 (proportionalPlanarPoissonLaw p)) := by
  have hOne := (expanded_partition_process_site_limit hδ hδ' hN hw h hz).1
  refine (tendsto_sqrtSizeSpectrum_of_positive_density_limit
    (fun i ↦ matrixLaw (W i) (N i/W i)) _ z p hp (hOne.congr' ?_)).congr' ?_
  · filter_upwards [hw] with i hi
    rw [Nat.mul_div_cancel' hi.2]
  · filter_upwards [hw] with i hi
    rw [Nat.mul_div_cancel' hi.2]

/-- Uniform comparison with the Poisson law of the actual local
intensity. For any open relation containing each Poisson law paired
with itself, the finite and limiting laws eventually satisfy that
relation simultaneously throughout the bulk. -/
theorem expanded_moving_law_relation (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {U : Set (ProbabilityMeasure PlanarVagueMeasure × ProbabilityMeasure PlanarVagueMeasure)}
    (hU : IsOpen U)
    (hd : ∀ p : Ioi (0:ℝ), (proportionalPlanarPoissonLaw p,proportionalPlanarPoissonLaw p) ∈ U) :
    ∀ᶠ i in l, ∀ z ∈ bulk δ, ∀ p : Ioi (0:ℝ), (p:ℝ) = bulkMeanDensityLimit (W i) z →
      (scaledBandSpectralPointProcessLaw (matrixLaw (W i) (N i/W i)) (Real.sqrt (N i:ℝ)) z,
        proportionalPlanarPoissonLaw p) ∈ U := by
  refine expanded_moving_site_lift hδ hδ' hN hw h
    (P:=fun w n z ↦ ∀ p : Ioi (0:ℝ), (p:ℝ) = bulkMeanDensityLimit w z →
      (scaledBandSpectralPointProcessLaw (matrixLaw w (n/w)) (Real.sqrt (n:ℝ)) z,
        proportionalPlanarPoissonLaw p) ∈ U) ?_
  intro w m hw' hm hr z hz p hp
  let q (k : ℕ) : Ioi (0:ℝ) :=
    ⟨bulkMeanDensityLimit (w k) (z k),expanded_moving_positive hδ hδ' (hw' k) (hz k)⟩
  have hq : Tendsto q atTop (𝓝 p) := tendsto_subtype_rng.mpr hp
  have h₁ := (expanded_moving_process_means hδ hδ' hw' hm hr hz p hp).1
  have h₂ : Tendsto (fun k ↦ proportionalPlanarPoissonLaw (q k)) atTop
      (𝓝 (proportionalPlanarPoissonLaw p)) :=
    tendsto_dilatedPlanarLaw (continuous_inverseSqrtScale.continuousAt.tendsto.comp hq)
      tendsto_const_nhds
  filter_upwards [(h₁.prodMk_nhds h₂).eventually (hU.mem_nhds (hd p))] with k hk p' hp'
  have he : p' = q k := Subtype.ext hp'
  rw [he,Nat.mul_div_cancel_left _ (hw' k)]
  exact hk

/-- In particular the approximation is uniform for every continuous
real-valued observable of the law. -/
theorem expanded_moving_observable (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {F : ProbabilityMeasure PlanarVagueMeasure → ℝ} (hf : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ bulk δ, ∀ p : Ioi (0:ℝ), (p:ℝ) = bulkMeanDensityLimit (W i) z →
      |F (scaledBandSpectralPointProcessLaw (matrixLaw (W i) (N i/W i)) (Real.sqrt (N i:ℝ)) z)
       - F (proportionalPlanarPoissonLaw p)| < ε := by
  exact expanded_moving_law_relation hδ hδ' hN hw h
    (U:={x | |F x.1 - F x.2| < ε})
    (isOpen_lt ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs continuous_const)
    (fun p ↦ by simp [hε])

end NHBandPoisson

