module

public import NHBandPoisson.RingDiscreteMassParseval

/-! Cyclic invariance forces every product of discrete Fourier modes
to have zero mean unless its total frequency is divisible by the length. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

theorem blockMassVectorFourierProduct_shift {L : ℕ} [NeZero L]
    {I : Type*} (s : Finset I) (j : I → ℤ) (a : Fin L) (x : Fin L → ℝ) :
    (∏ i ∈ s, blockMassVectorFourierCoordinate (j i) (cyclicBlockMassShift a x)) =
      fourier (∑ i ∈ s, j i) (blockCoordinate a : UnitAddCircle) *
        ∏ i ∈ s, blockMassVectorFourierCoordinate (j i) x := by
  rw [show (∏ i ∈ s, blockMassVectorFourierCoordinate (j i) (cyclicBlockMassShift a x)) =
    ∏ i ∈ s, fourier (j i) (blockCoordinate a : UnitAddCircle) * blockMassVectorFourierCoordinate (j i) x by
      simp only [blockMassVectorFourierCoordinate_shift],Finset.prod_mul_distrib]
  congr 1
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,fourier_add]

theorem integrable_ringWindowPhysicalMassFourierProduct {W L : ℕ} [NeZero L]
    (left : Bool) (U : Set ℂ) {I : Type*} (s : Finset I) (j : I → ℤ) :
    Integrable (fun x ↦ ∏ i ∈ s, blockMassVectorFourierCoordinate (j i) x)
      (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)) := by
  let G (x : Fin L → ℝ) := ∏ i ∈ s, blockMassVectorFourierCoordinate (j i) x
  have hG : Continuous G := continuous_finsetProd _ fun i _ ↦ continuous_blockMassVectorFourierCoordinate (j i)
  apply Integrable.of_bound hG.aestronglyMeasurable 1
  have hAll : ∀ᵐ x ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)),
      ∀ i : s, ‖blockMassVectorFourierCoordinate (j i) x‖ ≤ 1 :=
    ae_all_iff.mpr fun i ↦ ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one W L left U (j i)
  filter_upwards [hAll] with x hx
  change ‖G x‖ ≤ 1
  rw [show ‖G x‖ = ∏ i ∈ s, ‖blockMassVectorFourierCoordinate (j i) x‖ from norm_prod _ _,
    ← Finset.prod_const_one (s := s)]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ hx ⟨i,hi⟩

theorem integral_ringWindowPhysicalMassFourierProduct_eq_zero_of_not_dvd {W L : ℕ} [NeZero L]
    (hL : 1 < L) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    {I : Type*} (s : Finset I) (j : I → ℤ) (hj : ¬ (L:ℤ) ∣ ∑ i ∈ s, j i) :
    (∫ x, ∏ i ∈ s, blockMassVectorFourierCoordinate (j i) x
      ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))) = 0 := by
  let P := ringWindowPhysicalBlockMassProbability W L left U
  let μ := (P : Measure (Fin L → ℝ))
  let G (x : Fin L → ℝ) := ∏ i ∈ s, blockMassVectorFourierCoordinate (j i) x
  let T := cyclicBlockMassShift (1 : Fin L)
  let z := fourier (∑ i ∈ s, j i) (blockCoordinate (1 : Fin L) : UnitAddCircle)
  have hz : z ≠ 1 := fun he ↦ hj ((fourier_blockCoordinate_generator_eq_one_iff hL _).mp he)
  have hG : Continuous G := continuous_finsetProd _ fun i _ ↦ continuous_blockMassVectorFourierCoordinate (j i)
  have hMap : μ.map T = μ :=
    congrArg ProbabilityMeasure.toMeasure (ringWindowPhysicalBlockMassProbability_map_shift 1 left hU)
  have he : (∫ x, G x ∂μ) = z*(∫ x, G x ∂μ) := by
    calc
      _ = ∫ x, G x ∂μ.map T := by rw [hMap]
      _ = ∫ x, G (T x) ∂μ :=
        integral_map (measurable_cyclicBlockMassShift _).aemeasurable hG.aestronglyMeasurable
      _ = ∫ x, z*G x ∂μ := integral_congr_ae
        (ae_of_all _ fun x ↦ blockMassVectorFourierProduct_shift s j 1 x)
      _ = _ := integral_const_mul _ _
  exact (mul_eq_zero.mp (show (z-1)*(∫ x, G x ∂μ) = 0 by rw [sub_mul,one_mul,← he,sub_self])).resolve_left
    (sub_ne_zero.mpr hz)

end NHBandPoisson
