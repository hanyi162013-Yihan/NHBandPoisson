module

public import NHBandPoisson.CriticalRingExpectedGridFourierLaw

/-! Discrete characters and the deterministic Fourier bounds of
nonnegative scaled eigenvector block masses. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

namespace NHBandPoisson

private theorem fourier_grid_add {L : ℕ} [NeZero L] (j : ℤ) (a b : Fin L) :
    fourier j (blockCoordinate (b+a) : UnitAddCircle) =
      fourier j (blockCoordinate b : UnitAddCircle)*fourier j (blockCoordinate a : UnitAddCircle) := by
  rw [coe_blockCoordinate_add]
  simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]

theorem blockMassVectorFourierCoordinate_shift {L : ℕ} [NeZero L] (j : ℤ)
    (a : Fin L) (x : Fin L → ℝ) :
    blockMassVectorFourierCoordinate j (cyclicBlockMassShift a x) =
      fourier j (blockCoordinate a : UnitAddCircle)*blockMassVectorFourierCoordinate j x := by
  let C (j : ℤ) (b : Fin L) := fourier j (blockCoordinate b : UnitAddCircle)
  let H (b : Fin L) := C (-j) b*((x b-1:ℝ):ℂ)
  have hInv : C j a*C (-j) a = 1 := by
    dsimp only [C]
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  change ((L:ℝ)⁻¹) • (∑ b : Fin L, C (-j) b*((x (b+a)-1:ℝ):ℂ)) =
    C j a*(((L:ℝ)⁻¹) • ∑ b, H b)
  have hS : (∑ b : Fin L, H (b+a)) = ∑ b, H b := Equiv.sum_comp (Equiv.addRight a) H
  calc
    _ = ((L:ℝ)⁻¹) • (∑ b : Fin L, C j a*H (b+a)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [H,C]
      rw [fourier_grid_add]
      change _ = C j a*((C (-j) b*C (-j) a)*((x (b+a)-1:ℝ):ℂ))
      rw [show C j a*((C (-j) b*C (-j) a)*((x (b+a)-1:ℝ):ℂ)) =
        (C j a*C (-j) a)*(C (-j) b*((x (b+a)-1:ℝ):ℂ)) by ring,hInv,one_mul]
    _ = _ := by
      rw [← Finset.mul_sum,hS]
      simp only [Complex.real_smul]
      ring

theorem sum_fourier_blockCoordinate_eq_zero {L : ℕ} [NeZero L] {j : ℤ} {a : Fin L}
    (ha : fourier j (blockCoordinate a : UnitAddCircle) ≠ 1) :
    (∑ b : Fin L, fourier j (blockCoordinate b : UnitAddCircle)) = 0 := by
  let C (b : Fin L) := fourier j (blockCoordinate b : UnitAddCircle)
  have hS : (∑ b : Fin L, C (b+a)) = ∑ b, C b := Equiv.sum_comp (Equiv.addRight a) C
  have h : (∑ b : Fin L, C b)*C a = ∑ b, C b := by
    rw [Finset.sum_mul,← hS]
    apply Finset.sum_congr rfl
    intro b _
    exact (fourier_grid_add j a b).symm
  change C a ≠ 1 at ha
  exact (mul_eq_zero.mp (show (∑ b : Fin L, C b)*(C a-1) = 0 by rw [mul_sub,mul_one,h,sub_self])).resolve_right
    (sub_ne_zero.mpr ha)

theorem norm_blockMassVectorFourierCoordinate_le_one {L : ℕ} [NeZero L] (j : ℤ)
    (x : Fin L → ℝ) (hx : ∀ b, 0 ≤ x b) (hSum : (∑ b, x b) ≤ L) :
    ‖blockMassVectorFourierCoordinate j x‖ ≤ 1 := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hX : 0 ≤ ∑ b, x b := Finset.sum_nonneg fun b _ ↦ hx b
  let C (b : Fin L) := fourier (-j) (blockCoordinate b : UnitAddCircle)
  change ‖((L:ℝ)⁻¹) • ∑ b, C b*((x b-1:ℝ):ℂ)‖ ≤ 1
  by_cases hConst : ∀ b, C b = 1
  · have he : (∑ b, C b*((x b-1:ℝ):ℂ)) = (((∑ b, x b)-(L:ℝ):ℝ):ℂ) := by
      push_cast
      simp [hConst,Finset.sum_sub_distrib]
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hSum)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hX] : -((∑ b, x b)-(L:ℝ)) ≤ L)
      (inv_nonneg.mpr hL.le)).trans_eq (inv_mul_cancel₀ hL.ne')
  · push Not at hConst
    obtain ⟨a,ha⟩ := hConst
    have hS : (∑ b, C b) = 0 := sum_fourier_blockCoordinate_eq_zero ha
    have he : (∑ b, C b*((x b-1:ℝ):ℂ)) = ∑ b, C b*(x b:ℂ) := by
      push_cast
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hS,sub_zero]
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hL.le)).trans ?_
    have hB : (∑ b, ‖C b*(x b:ℂ)‖) = ∑ b, x b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [norm_mul,show ‖C b‖ = 1 from Circle.norm_coe _,one_mul,Complex.norm_real,
        Real.norm_of_nonneg (hx b)]
    rw [hB]
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hL.le)).trans_eq (inv_mul_cancel₀ hL.ne')

private theorem norm_fourier_orderedRightLine_le_one {W L : ℕ} [NeZero L] (j : ℤ)
    (A : BandMatrix W L) (i : Fin (Fintype.card (Site W L))) :
    ‖blockMassVectorFourierCoordinate j (scaledPhysicalBlockMass (orderedRightLine A i))‖ ≤ 1 := by
  apply norm_blockMassVectorFourierCoordinate_le_one
  · exact fun b ↦ mul_nonneg (Nat.cast_nonneg _) (markedBlockMass_orderedRightLine_nonneg_le_one A i b).1
  · change (∑ b, (L:ℝ)*markedBlockMass (orderedRightLine A i) b) ≤ L
    by_cases hA : A.charpoly.Separable
    · rw [← Finset.mul_sum,sum_markedBlockMass_orderedRightLine_eq_one hA,mul_one]
    · simp [orderedRightLine,hA,markedBlockMass]

set_option maxHeartbeats 2000000 in
theorem ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one
    (W L : ℕ) [NeZero L] (left : Bool) (U : Set ℂ) (j : ℤ) :
    ∀ᵐ x ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ)),
      ‖blockMassVectorFourierCoordinate j x‖ ≤ 1 := by
  let D : Set (Fin L → ℝ) := {x | ‖blockMassVectorFourierCoordinate j x‖ ≤ 1}
  let F := scaledPhysicalBlockMass (W := W) (L := L)
  let μ := orientedRingEigenpairCountingMeasure W L left
  let ρ := ringWindowMarkIntensity left U F
  have hD : MeasurableSet D := measurableSet_le
    (continuous_blockMassVectorFourierCoordinate j).norm.measurable measurable_const
  have hF := measurable_scaledPhysicalBlockMass W L
  have hAE : ∀ᵐ p ∂μ, F p.2 ∈ D := by
    dsimp only [μ]
    cases left
    · rw [orientedRingEigenpairCountingMeasure,ite_eq_right Bool.false_ne_true,
        rightEigenpairCountingMeasure,ae_finsetSum_measure_iff]
      intro i _
      exact (ae_map_iff (measurable_indexedRightEigenpair i).aemeasurable (hF.comp measurable_snd hD)).mpr
        (ae_of_all _ fun A ↦ norm_fourier_orderedRightLine_le_one j A i)
    · rw [orientedRingEigenpairCountingMeasure,ite_eq_left rfl,
        leftEigenpairCountingMeasure,ae_finsetSum_measure_iff]
      intro i _
      exact (ae_map_iff (measurable_indexedLeftEigenpair i).aemeasurable (hF.comp measurable_snd hD)).mpr
        (ae_of_all _ fun A ↦ norm_fourier_orderedRightLine_le_one j Aᴴ i)
  change ∀ᵐ x ∂normalizeMeasureOr (Measure.dirac 0) ρ, x ∈ D
  unfold normalizeMeasureOr
  by_cases h : ρ univ = 0
  · rw [ite_eq_left h,ae_dirac_eq]
    exact norm_blockMassVectorFourierCoordinate_le_one j 0 (fun _ ↦ le_rfl) (by simp)
  · rw [ite_eq_right h,ProbabilityTheory.cond,Measure.restrict_univ]
    apply Measure.ae_smul_measure ?_ _
    exact (ae_map_iff (hF.comp measurable_snd).aemeasurable hD).mpr (ae_restrict_of_ae hAE)

end NHBandPoisson
