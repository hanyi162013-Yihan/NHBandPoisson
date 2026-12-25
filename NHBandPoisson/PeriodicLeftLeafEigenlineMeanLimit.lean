module

public import NHBandPoisson.PeriodicLeafEigenlineMeanLimit
public import NHBandPoisson.PeriodicMeanDensityRotation

/-! Conjugate transposition gives the same physical-piece expected
count limit for the actual left eigenlines. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Matrix Topology ComplexConjugate

namespace NHBandPoisson

variable {W L : ℕ}

def periodicLeftLeafWindowCount (P : OpenPathPartition L) (i : P.Leaf)
    (U : Set ℂ) (ε : ℝ) (A : BandMatrix W L) : ℝ :=
  periodicRightLeafWindowCount P i (Complex.conjCLE ⁻¹' U) ε Aᴴ

theorem measurable_periodicLeftLeafWindowCount (P : OpenPathPartition L) (i : P.Leaf)
    {U : Set ℂ} (hU : MeasurableSet U) (ε : ℝ) :
    Measurable (periodicLeftLeafWindowCount P i U ε : BandMatrix W L → ℝ) :=
  (measurable_periodicRightLeafWindowCount P i (Complex.conjCLE.continuous.measurable hU) ε).comp
    (continuous_adjoint W L).measurable

theorem integral_periodicLeftLeafWindowCount_eq_conjugateRight (P : OpenPathPartition L) (i : P.Leaf)
    {U : Set ℂ} (hU : MeasurableSet U) (ε : ℝ) :
    (∫ A : BandMatrix W L,periodicLeftLeafWindowCount P i U ε A ∂matrixLaw W L)=
      ∫ A : BandMatrix W L,periodicRightLeafWindowCount P i (Complex.conjCLE ⁻¹' U) ε A ∂matrixLaw W L := by
  let μ := matrixLaw W L
  let F (A : BandMatrix W L) := periodicRightLeafWindowCount P i (Complex.conjCLE ⁻¹' U) ε A
  have hF : Measurable F := measurable_periodicRightLeafWindowCount P i (Complex.conjCLE.continuous.measurable hU) ε
  change (∫ A,F Aᴴ ∂μ)=∫ A,F A ∂μ
  rw [← integral_map (continuous_adjoint W L).measurable.aemeasurable hF.aestronglyMeasurable,
    matrixLaw_map_adjoint]

theorem conj_preimage_unfoldedWindow (s : ℝ) (z : ℂ) (B : Set ℂ) :
    Complex.conjCLE ⁻¹' ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B)=
      (fun w : ℂ ↦ (s:ℂ)*(w-Complex.conjCLE z)) ⁻¹' (Complex.conjCLE ⁻¹' B) := by
  ext w
  change (s:ℂ)*(Complex.conjCLE w-z)∈B ↔ Complex.conjCLE ((s:ℂ)*(w-Complex.conjCLE z))∈B
  have hs : star (s:ℂ)=(s:ℂ) := Complex.conj_ofReal s
  simp only [Complex.conjCLE_apply,map_mul,map_sub,starRingEnd_apply,star_star,hs]

universe u

def BulkPeriodicLeftLeafWindowMeanLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf)
        (p : I → ℝ),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i))) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B → ∀ i : I,
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
              periodicLeftLeafWindowCount (P n) (e n i)
                ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B)
                (poissonLocalizationTolerance (W n) (W n*L n)) A ∂matrixLaw (W n) (L n))
              atTop (𝓝 (p i*volume.real B))

theorem bulkPeriodicLeftLeafWindowMeanLimit_of_right
    (hRight : BulkPeriodicRightLeafWindowMeanLimit.{u}) :
    BulkPeriodicLeftLeafWindowMeanLimit.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e p hp z hz B hB hBb i s
  let v (n : ℕ) := Complex.conjCLE (z n)
  let D := Complex.conjCLE ⁻¹' B
  have hv (n : ℕ) : v n∈bulk δ := by
    change ‖conj (z n)‖^2≤1-δ
    rw [show ‖conj (z n)‖=‖z n‖ from norm_star _]
    exact hz n
  have hD : MeasurableSet D := Complex.conjCLE.continuous.measurable hB
  have hDb : Bornology.IsBounded D :=
    Complex.conjLIE.isometry.antilipschitzWith.isBounded_preimage hBb
  have hVol : volume.real D=volume.real B := by
    change ((volume:Measure ℂ) (Complex.conjLIE ⁻¹' B)).toReal=((volume:Measure ℂ) B).toReal
    rw [← Measure.map_apply Complex.conjLIE.continuous.measurable hB,Complex.conjLIE.measurePreserving.map_eq]
  have hs (n : ℕ) : Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n))=s n := by
    dsimp only [v,s]
    rw [show bulkMeanDensityLimit (W n) (Complex.conjCLE (z n))=bulkMeanDensityLimit (W n) (z n) from
      bulkMeanDensityLimit_conj (hW n) hδ hδ' (hz n)]
  have h := hRight δ hδ hδ' W L hW hL hN hScale I P e p hp v hv D hD hDb i
  rw [hVol] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  let ε := poissonLocalizationTolerance (W n) (W n*L n)
  let U := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
  have hU : MeasurableSet U := ((measurable_id.sub_const (z n)).const_mul (s n:ℂ)) hB
  change (∫ A : BandMatrix (W n) (L n),periodicRightLeafWindowCount (P n) (e n i)
    ((fun w : ℂ ↦ ((Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (v n)):ℝ):ℂ)*(w-v n)) ⁻¹' D)
      ε A ∂matrixLaw (W n) (L n))=
    (∫ A : BandMatrix (W n) (L n),periodicLeftLeafWindowCount (P n) (e n i) U ε A ∂matrixLaw (W n) (L n))
  rw [integral_periodicLeftLeafWindowCount_eq_conjugateRight (P n) (e n i) hU ε,hs n]
  unfold U
  rw [conj_preimage_unfoldedWindow]

end NHBandPoisson
