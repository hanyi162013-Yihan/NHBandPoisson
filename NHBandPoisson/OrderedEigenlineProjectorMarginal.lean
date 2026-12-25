module

public import NHBandPoisson.OrderedEigenlineProjectorDiagonal
public import NHBandPoisson.UnitGramOrderedComplexMarginalLaw
public import NHBandPoisson.CircularGaussianProductAtomless

/-! For each selected line, the full limiting projector has the law of the
outer product of one iid circular Gaussian sequence independent of geometry. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 6400000 in
theorem map_orderedGaussianProjectionProjectorGeometryLaw_eigenline
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (j : I) :
    (orderedGaussianProjectionProjectorGeometryLaw Q : Measure (X × (ℕ × ℕ → I → ℂ))).map
      (fun p ↦ (p.1, fun rs ↦ p.2 rs j)) =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).prod
        ((Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))).map
          (fun z p ↦ z p.1 * conj (z p.2))) := by
  let A := X × (ℕ → I → ℂ)
  let B := X × (ℕ × ℕ → I → ℂ)
  let μ : Measure A := orderedComplexGaussianProjectionRowsWithGeometryLaw Q
  let P (p : A) : B := (p.1, complexProjectionRowProjectors p.2)
  let T (p : B) := (p.1, fun rs ↦ p.2 rs j)
  let S (p : A) := (p.1, fun r ↦ p.2 r j)
  let M (v : ℕ → ℂ) (rs : ℕ × ℕ) := v rs.1 * conj (v rs.2)
  have hPC : Continuous P := continuous_fst.prodMk
    (continuous_complexProjectionRowProjectors.comp continuous_snd)
  have hTC : Continuous T := continuous_fst.prodMk (continuous_pi fun rs ↦
    (continuous_apply j).comp ((continuous_apply rs).comp continuous_snd))
  have hSC : Continuous S := continuous_fst.prodMk (continuous_pi fun r ↦
    (continuous_apply j).comp ((continuous_apply r).comp continuous_snd))
  have hMC : Continuous M := continuous_pi fun rs ↦ (continuous_apply rs.1).mul
    (Complex.continuous_conj.comp (continuous_apply rs.2))
  have hEq : T ∘ P = Prod.map id M ∘ S := rfl
  change (μ.map P).map T = _
  rw [Measure.map_map hTC.measurable hPC.measurable, hEq,
    ← Measure.map_map (measurable_id.prodMap hMC.measurable) hSC.measurable]
  change ((orderedComplexGaussianProjectionRowsWithGeometryLaw Q : Measure A).map S).map _ = _
  rw [map_orderedComplexGaussianProjectionRowsWithGeometryLaw_eigenline Q hQ j,
    ← Measure.map_prod_map _ _ measurable_id hMC.measurable, Measure.map_id]

set_option maxHeartbeats 6500000 in
theorem map_orderedGaussianProjectionProjectorGeometryLaw_offDiagonal
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (rs : ℕ × ℕ) (hrs : rs.1 ≠ rs.2) (j : I) :
    (orderedGaussianProjectionProjectorGeometryLaw Q : Measure (X × (ℕ × ℕ → I → ℂ))).map
      (fun p ↦ (p.1, p.2 rs j)) =
      ((Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst).prod
        (((circularGaussian (1 / 2)).prod (circularGaussian (1 / 2))).map
          (fun p : ℂ × ℂ ↦ p.2 * conj p.1)) := by
  let A := X × (ℕ × ℕ → I → ℂ)
  let ν : Measure A := orderedGaussianProjectionProjectorGeometryLaw Q
  let η := circularGaussian (1 / 2)
  let κ := Measure.infinitePi (fun _ : ℕ ↦ η)
  let μ := (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst
  let R (p : A) := (p.1, fun rs ↦ p.2 rs j)
  let M (v : ℕ → ℂ) (st : ℕ × ℕ) := v st.1 * conj (v st.2)
  let E (v : ℕ → ℂ) := (v rs.2, v rs.1)
  let F (p : ℂ × ℂ) := p.2 * conj p.1
  let T (p : X × (ℕ × ℕ → ℂ)) := (p.1, p.2 rs)
  have hR : Measurable R := measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply s).comp measurable_snd))
  have hM : Measurable M := measurable_pi_iff.mpr fun st ↦
    (measurable_pi_apply st.1).mul (Complex.continuous_conj.measurable.comp (measurable_pi_apply st.2))
  have hE : Measurable E := (measurable_pi_apply rs.2).prodMk (measurable_pi_apply rs.1)
  have hF : Measurable F := (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
  have hT : Measurable T := measurable_fst.prodMk ((measurable_pi_apply rs).comp measurable_snd)
  have hEMap : κ.map E = η.prod η := Measure.infinitePi_map_eval_prod hrs.symm
  change ν.map (T ∘ R) = μ.prod ((η.prod η).map F)
  rw [← Measure.map_map hT hR]
  change ((orderedGaussianProjectionProjectorGeometryLaw Q : Measure A).map R).map T = _
  rw [map_orderedGaussianProjectionProjectorGeometryLaw_eigenline Q hQ j]
  change (μ.prod (κ.map M)).map (Prod.map id (fun v : ℕ × ℕ → ℂ ↦ v rs)) = _
  rw [← Measure.map_prod_map μ (κ.map M) measurable_id (measurable_pi_apply rs), Measure.map_id,
    Measure.map_map (measurable_pi_apply rs) hM]
  change μ.prod (κ.map (F ∘ E)) = _
  rw [← Measure.map_map hF hE, hEMap]

set_option maxHeartbeats 6500000 in
theorem ae_orderedGaussianProjectionProjectorGeometryLaw_offDiagonalPart_ne
    (Q : ProbabilityMeasure (X × GaussianCovarianceCone (I × Fin 2)))
    (hQ : ∀ᵐ q ∂(Q : Measure (X × GaussianCovarianceCone (I × Fin 2))), q.2 ∈ unitGramCovariances I)
    (rs : ℕ × ℕ) (hrs : rs.1 ≠ rs.2) (j : I) (imag : Bool) (t : ℝ) :
    ∀ᵐ p ∂(orderedGaussianProjectionProjectorGeometryLaw Q : Measure (X × (ℕ × ℕ → I → ℂ))),
      complexPart imag (p.2 rs j) ≠ t := by
  let A := X × (ℕ × ℕ → I → ℂ)
  let ν : Measure A := orderedGaussianProjectionProjectorGeometryLaw Q
  let η := circularGaussian (1 / 2)
  let μ := (Q : Measure (X × GaussianCovarianceCone (I × Fin 2))).map Prod.fst
  let F (p : ℂ × ℂ) := p.2 * conj p.1
  let R (p : A) := (p.1, p.2 rs j)
  have hR : Measurable R := measurable_fst.prodMk
    ((measurable_pi_apply j).comp ((measurable_pi_apply rs).comp measurable_snd))
  have hF : Measurable F := (continuous_snd.mul (Complex.continuous_conj.comp continuous_fst)).measurable
  have hSet : MeasurableSet {z : ℂ | complexPart imag z ≠ t} :=
    ((continuous_complexPart imag).measurable (measurableSet_singleton t)).compl
  have hEntry : ∀ᵐ v ∂(η.prod η).map F, complexPart imag v ≠ t :=
    (ae_map_iff hF.aemeasurable hSet).mpr
      (ae_circularGaussian_prod_mul_conj_complexPart_ne (by norm_num) (by norm_num) imag t)
  have hRead : MeasurePreserving Prod.snd (μ.prod ((η.prod η).map F)) ((η.prod η).map F) :=
    measurePreserving_snd
  have h : ∀ᵐ p ∂ν.map R, complexPart imag p.2 ≠ t := by
    change ∀ᵐ p ∂(orderedGaussianProjectionProjectorGeometryLaw Q : Measure A).map R, complexPart imag p.2 ≠ t
    rw [map_orderedGaussianProjectionProjectorGeometryLaw_offDiagonal Q hQ rs hrs j]
    exact hRead.quasiMeasurePreserving.ae hEntry
  exact ae_of_ae_map hR.aemeasurable h

end NHBandPoisson
