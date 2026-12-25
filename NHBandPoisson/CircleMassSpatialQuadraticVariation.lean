module

public import NHBandPoisson.CriticalRingFourierHalfOrderDivergence

/-! Averaging dyadic quadratic variation over the grid origin gives
the translation-invariant increment energy of a profile. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def circleMassGridVariation (m : ℕ) (f : C(UnitAddCircle, ℝ)) (u : UnitAddCircle) : ℝ :=
  ∑ i : Fin (2^m),
    (f (((unitDyadicGrid m i.succ:ℝ):UnitAddCircle)+u) -
      f (((unitDyadicGrid m i.castSucc:ℝ):UnitAddCircle)+u))^2

theorem continuous_circleMassGridVariation (m : ℕ) :
    Continuous (fun p : C(UnitAddCircle, ℝ) × UnitAddCircle ↦ circleMassGridVariation m p.1 p.2) := by
  apply continuous_finsetSum
  intro i _
  have hE (v : UnitAddCircle) : Continuous (fun p : C(UnitAddCircle, ℝ) × UnitAddCircle ↦ p.1 (v+p.2)) :=
    continuous_fst.eval (continuous_const.add continuous_snd)
  exact ((hE _).sub (hE _)).fun_pow 2

theorem circleMassGridVariation_nonneg (m : ℕ) (f : C(UnitAddCircle, ℝ)) (u : UnitAddCircle) :
    0 ≤ circleMassGridVariation m f u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem circleMassGridVariation_translate (m : ℕ) (f : C(UnitAddCircle, ℝ)) (u : UnitAddCircle) :
    circleMassGridVariation m (circleMassTranslate u f) 0 = circleMassGridVariation m f u := by
  unfold circleMassGridVariation
  simp only [add_zero,circleMassTranslate,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

theorem circleMassGridVariation_ringPeriodicPath (m : ℕ) {f : C(unitInterval, ℝ)} (hf : f 1 = f 0) :
    circleMassGridVariation m (ringPeriodicPath f) 0 = unitDyadicQuadraticVariation m f := by
  unfold circleMassGridVariation unitDyadicQuadraticVariation unitDyadicPathIncrements
  simp only [add_zero,ringPeriodicPath_apply_coe_of_loop f hf]

theorem integral_circleMassGridVariation (m : ℕ) (f : C(UnitAddCircle, ℝ)) :
    let t := ((2:ℝ)^m)⁻¹
    (∫ u, circleMassGridVariation m f u ∂haarAddCircle) =
      (2:ℝ)^m*∫ u : UnitAddCircle, (f (u+(t:UnitAddCircle))-f u)^2 ∂haarAddCircle := by
  intro t
  let h := (t:UnitAddCircle)
  let F (u : UnitAddCircle) := (f (u+h)-f u)^2
  let b (i : Fin (2^m)) : UnitAddCircle := ((unitDyadicGrid m i.castSucc:ℝ):UnitAddCircle)
  let a (i : Fin (2^m)) : UnitAddCircle := ((unitDyadicGrid m i.succ:ℝ):UnitAddCircle)
  have hStep (i : Fin (2^m)) : a i = b i+h := by
    have he := unitDyadicGrid_adjacent_sub m i
    have ht : (((2^m:ℕ):ℝ))⁻¹ = t := by simp [t]
    rw [ht] at he
    have he' : (unitDyadicGrid m i.succ:ℝ) = (unitDyadicGrid m i.castSucc:ℝ)+t := by linarith only [he]
    unfold a b h
    rw [← AddCircle.coe_add,← he']
  have he (u : UnitAddCircle) : circleMassGridVariation m f u = ∑ i : Fin (2^m), F (u+b i) := by
    unfold circleMassGridVariation
    apply Finset.sum_congr rfl
    intro i _
    change (f (a i+u)-f (b i+u))^2 = _
    rw [hStep]
    unfold F
    rw [show b i+h+u = u+b i+h by abel,add_comm u (b i)]
  have hF : Continuous F := ((f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous).pow 2
  simp_rw [he]
  have hI (i : Fin (2^m)) : Integrable (fun u : UnitAddCircle ↦ F (u+b i)) haarAddCircle :=
    (hF.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ ↦ hI i)]
  simp only [integral_add_right_eq_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rfl

theorem circleMassFourierCoordinate_sub_add_one (j : ℤ) (f g : C(UnitAddCircle, ℝ)) :
    circleMassFourierCoordinate j (f-g+1) =
      circleMassFourierCoordinate j f-circleMassFourierCoordinate j g := by
  have h (x : C(UnitAddCircle, ℝ)) :
      Integrable (fun t : UnitAddCircle ↦ fourier (-j) t*((x t-1:ℝ):ℂ)) haarAddCircle :=
    (((fourier (-j) : C(UnitAddCircle, ℂ)).continuous).mul
      (Complex.continuous_ofReal.comp (x.continuous.sub continuous_const))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  unfold circleMassFourierCoordinate fourierCoeff
  simp only [smul_eq_mul]
  rw [← integral_sub (h f) (h g)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,add_sub_cancel_right]
  push_cast
  ring

theorem norm_fourier_unitAddCircle_coe_sub_one_sq (j : ℤ) (t : ℝ) :
    ‖fourier j (t:UnitAddCircle)-1‖^2 = 2*(1-Real.cos (2*Real.pi*(j:ℝ)*t)) := by
  let z := fourier j (t:UnitAddCircle)
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have h : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  change ‖z-1‖^2 = _
  rw [← re_fourier_unitAddCircle_coe (j := j),← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  change (z.re-1)*(z.re-1)+z.im*z.im = 2*(1-z.re)
  nlinarith only [h]

theorem hasSum_circleMassIncrementEnergy_cos (f : C(UnitAddCircle, ℝ)) (t : ℝ) :
    HasSum (fun j : ℤ ↦ 2*((1-Real.cos (2*Real.pi*(j:ℝ)*t))*‖circleMassFourierCoordinate j f‖^2))
      (∫ u : UnitAddCircle, (f (u+(t:UnitAddCircle))-f u)^2 ∂haarAddCircle) := by
  let h := (t:UnitAddCircle)
  let g := circleMassTranslate h f-f+1
  have hZ (j : ℤ) : circleMassFourierCoordinate j g = (fourier j h-1)*circleMassFourierCoordinate j f := by
    unfold g
    rw [circleMassFourierCoordinate_sub_add_one,circleMassFourierCoordinate_translate,sub_mul,one_mul]
  have hG : circleMassEnergy g = ∫ u : UnitAddCircle, (f (u+(t:UnitAddCircle))-f u)^2 ∂haarAddCircle := by
    unfold circleMassEnergy
    apply integral_congr_ae
    exact ae_of_all _ fun u ↦ by
      change ((f (u+h)-f u+1)-1)^2 = _
      rw [add_sub_cancel_right]
  have h := hasSum_sq_circleMassFourierCoordinate g
  rw [hG] at h
  convert h using 1
  funext j
  rw [hZ,norm_mul,mul_pow,norm_fourier_unitAddCircle_coe_sub_one_sq]
  ring

theorem tendsto_integral_circleMassGridVariation_zero_of_frequency_summable (f : C(UnitAddCircle, ℝ))
    (hW : Summable (fun j : ℤ ↦ |(j:ℝ)| * ‖circleMassFourierCoordinate j f‖^2)) :
    Tendsto (fun m ↦ ∫ u, circleMassGridVariation m f u ∂haarAddCircle) atTop (𝓝 0) := by
  let w (j : ℤ) := ‖circleMassFourierCoordinate j f‖^2
  have hw : Summable w := (hasSum_sq_circleMassFourierCoordinate f).summable
  have hC (j : ℤ) : ‖(w j:ℂ) • (fourier j : C(UnitAddCircle, ℂ))‖ ≤ w j := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_right (sq_nonneg _)
    exact (ContinuousMap.norm_le _ zero_le_one).mpr (fun t ↦ le_of_eq (Circle.norm_coe _))
  let K := ∑' j : ℤ, (w j:ℂ) • (fourier j : C(UnitAddCircle, ℂ))
  have hSeries : HasSum (fun j : ℤ ↦ (w j:ℂ) • fourier j) K :=
    (hw.of_norm_bounded hC).hasSum
  let t (m : ℕ) := ((2:ℝ)^m)⁻¹
  have hT : Tendsto t atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop
  have h := tendsto_covarianceDrop_div_zero_of_summable_frequency_energy (fun _ ↦ sq_nonneg _)
    hW hSeries hT (fun _ ↦ by dsimp [t]; positivity)
  have h₂ := h.const_mul 2
  rw [mul_zero] at h₂
  refine h₂.congr fun m ↦ ?_
  have he := (hasSum_circleMassIncrementEnergy_cos f (t m)).tsum_eq
  rw [tsum_mul_left,(hasSum_fourier_covarianceDrop_cos hSeries (t m)).tsum_eq] at he
  rw [integral_circleMassGridVariation]
  change 2*(((K 0).re-(K (t m:UnitAddCircle)).re)/t m) =
    (2:ℝ)^m*∫ u : UnitAddCircle, (f (u+(t m:UnitAddCircle))-f u)^2 ∂haarAddCircle
  rw [← he,div_eq_mul_inv,show (t m)⁻¹ = (2:ℝ)^m by simp [t]]
  ring

end NHBandPoisson
