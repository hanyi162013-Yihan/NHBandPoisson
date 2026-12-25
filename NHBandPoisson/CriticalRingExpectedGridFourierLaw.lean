module

public import NHBandPoisson.RingGridMassFourierReadout
public import NHBandPoisson.CriticalRingExpectedMassStationaryMean

/-! On every averaged critical profile subsequence, the joint laws
of finitely many physical discrete Fourier modes converge. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def blockMassVectorFourierCoordinate {L : ℕ} (j : ℤ) (x : Fin L → ℝ) : ℂ :=
  ((L:ℝ)⁻¹) • ∑ b : Fin L, fourier (-j) (blockCoordinate b : UnitAddCircle)*((x b-1:ℝ):ℂ)

theorem continuous_blockMassVectorFourierCoordinate {L : ℕ} (j : ℤ) :
    Continuous (blockMassVectorFourierCoordinate (L := L) j) := by
  unfold blockMassVectorFourierCoordinate
  have h : Continuous (fun x : Fin L → ℝ ↦
      ∑ b : Fin L, fourier (-j) (blockCoordinate b : UnitAddCircle)*((x b-1:ℝ):ℂ)) := by
    apply continuous_finsetSum
    intro b _
    exact continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply b).sub continuous_const))
  exact h.const_smul ((L:ℝ)⁻¹)

theorem ringGridMassFourierCoordinate_eq_blockMassVectorFourierCoordinate
    (L : ℕ) (j : ℤ) (f : C(unitInterval, ℝ)) :
    ringGridMassFourierCoordinate L j f = blockMassVectorFourierCoordinate j
      (fun b : Fin L ↦ f (quadraticRingSiteTime b)) := by
  rw [ringGridMassFourierCoordinate,complexPathMean_ringPathSiteMean_eq_sum]
  rfl

theorem norm_blockMassVectorFourierCoordinate_le {L : ℕ} (hL : 0 < L) (j : ℤ)
    (x : Fin L → ℝ) {D : ℝ} (hD : ∀ b, ‖x b-1‖ ≤ D) :
    ‖blockMassVectorFourierCoordinate j x‖ ≤ D := by
  have hL₀ : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  unfold blockMassVectorFourierCoordinate
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hL₀.le)).trans ?_
  have h1 : (∑ b : Fin L, ‖fourier (-j) (blockCoordinate b : UnitAddCircle)*((x b-1:ℝ):ℂ)‖)
      ≤ (L:ℝ)*D := by
    calc
      _ ≤ ∑ _ : Fin L, D := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul,show ‖fourier (-j) (blockCoordinate b : UnitAddCircle)‖ = 1 from Circle.norm_coe _,
          one_mul,Complex.norm_real]
        exact hD b
      _ = _ := by simp [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL₀.le)).trans_eq
    (by rw [← mul_assoc,inv_mul_cancel₀ hL₀.ne',one_mul])

theorem norm_ringGridMassFourierCoordinate_le {L : ℕ} (hL : 0 < L) (j : ℤ)
    (f : C(unitInterval, ℝ)) : ‖ringGridMassFourierCoordinate L j f‖ ≤ ‖f‖+1 := by
  rw [ringGridMassFourierCoordinate_eq_blockMassVectorFourierCoordinate]
  apply norm_blockMassVectorFourierCoordinate_le hL
  intro b
  exact (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add (f.norm_coe_le_norm _) le_rfl)

def ringGridMassFourierFamily {I : Type*} (L : ℕ) (j : I → ℤ) (f : C(unitInterval, ℝ)) : I → ℂ :=
  fun i ↦ ringGridMassFourierCoordinate L (j i) f

def circleMassFourierFamily {I : Type*} (j : I → ℤ) (f : C(UnitAddCircle, ℝ)) : I → ℂ :=
  fun i ↦ circleMassFourierCoordinate (j i) f

def blockMassVectorFourierFamily {L : ℕ} {I : Type*} (j : I → ℤ) (x : Fin L → ℝ) : I → ℂ :=
  fun i ↦ blockMassVectorFourierCoordinate (j i) x

theorem ringWindowScaledMassProbability_map_gridFourier_eq_physical
    {I : Type*} [Fintype I] (j : I → ℤ)
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) :
    (ringWindowScaledMassProbability (W := m+2) k left U).map (ringGridMassFourierFamily (k+1) j) =
      (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map (blockMassVectorFourierFamily j) := by
  let P := ringWindowScaledMassProbability (W := m+2) k left U
  let R := ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U
  let F := ringGridMassFourierFamily (k+1) j
  let G := blockMassVectorFourierFamily (L := k+1) j
  let E := ringPeriodicPathEvalFamily (fun b : Fin (k+1) ↦ (blockCoordinate b : UnitAddCircle))
  have hG : Measurable G := (continuous_pi fun i ↦ continuous_blockMassVectorFourierCoordinate (j i)).measurable
  have hE : Measurable E := (continuous_ringPeriodicPathEvalFamily _).measurable
  have hAE : F =ᵐ[(P : Measure C(unitInterval, ℝ))] G ∘ E := by
    filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := m+2) k left U] with f hf
    have he (b : Fin (k+1)) : E f b = f (quadraticRingSiteTime b) :=
      ringPeriodicPathEval_at_site hf b
    funext i
    change ringGridMassFourierCoordinate (k+1) (j i) f = blockMassVectorFourierCoordinate (j i) (E f)
    rw [ringGridMassFourierCoordinate_eq_blockMassVectorFourierCoordinate,funext he]
  have he := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hCount
      (id : Fin (k+1) → Fin (k+1)))
  simp only [ProbabilityMeasure.toMeasure_map] at he
  change (P : Measure C(unitInterval, ℝ)).map E =
    (R : Measure (Fin (k+1) → ℝ)).map (fun x i ↦ x i) at he
  rw [show (fun (x : Fin (k+1) → ℝ) i ↦ x i) = id from rfl,Measure.map_id] at he
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure C(unitInterval, ℝ)).map F = (R : Measure (Fin (k+1) → ℝ)).map G
  rw [Measure.map_congr hAE,← Measure.map_map hG hE,he]

theorem tendsto_ringWindowPhysicalMassFourierFamily_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) {I : Type*} [Fintype I] (j : I → ℤ) :
    Tendsto (fun n ↦ (ringWindowPhysicalBlockMassProbability (m n+2) (k n+1) left (U n)).map
      (blockMassVectorFourierFamily j)) atTop
      (𝓝 ((R.map ringPeriodicPath).map (circleMassFourierFamily j))) := by
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  let F (n : ℕ) := ringGridMassFourierFamily (L n) j
  let G (f : C(unitInterval, ℝ)) (i : I) := intervalMassFourierCoordinate (j i) f
  have hF (n : ℕ) : Measurable (F n) :=
    (continuous_pi fun i ↦ continuous_ringGridMassFourierCoordinate (L n) (j i)).measurable
  have hG : Continuous G := continuous_pi fun i ↦ continuous_intervalMassFourierCoordinate (j i)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hMap := tendsto_probabilityMeasure_map_of_varying_readout (P := P) hWeak F hF G hG
    (fun ψ hψ _ _ hf ↦ tendsto_pi_nhds.mpr fun i ↦
      tendsto_ringGridMassFourierCoordinate_of_tendsto (L ∘ ψ) (fun _ ↦ Nat.succ_pos _) (hL.comp hψ) (j i) hf)
  have hEq : R.map G = (R.map ringPeriodicPath).map (circleMassFourierFamily j) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hZ : Measurable (circleMassFourierFamily j) :=
      (continuous_pi fun i ↦ continuous_circleMassFourierCoordinate (j i)).measurable
    rw [Measure.map_map hZ continuous_ringPeriodicPath.measurable]
    apply Measure.map_congr
    filter_upwards [ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak] with f hf
    exact funext fun i ↦ intervalMassFourierCoordinate_eq_circle hf (j i)
  rw [hEq] at hMap
  refine hMap.congr' ?_
  filter_upwards [hBulk,hCount] with n hn hCn
  exact ringWindowScaledMassProbability_map_gridFourier_eq_physical j (m n) (k n) (hk n) left (hU n) hn hCn

end NHBandPoisson
