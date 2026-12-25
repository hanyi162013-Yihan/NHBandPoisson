module

public import NHBandPoisson.CrossoverConeHeatTransitionDensity

/-! At every positive time the invariant-volume heat density is
maximized on the diagonal. Its maximum is the return density. -/

public noncomputable section

open Function Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ

theorem crossoverConeContinuousRadialHeatKernel_identity_factor {k : ℕ} (T : ℝ) (x : V[k]) :
    crossoverConeContinuousRadialHeatKernel T 0 x =
      crossoverConeContinuousRadialHeatKernel T (0:V[k]) 0 *
        ((∏ i, Real.exp (-(x i)^2/(2*T)))/crossoverConeWeylRatio x) := by
  rw [crossoverConeContinuousRadialHeatKernel_zero]
  unfold crossoverConeContinuousRadialHeatKernel crossoverConeGaussianOrbitalFactor crossoverConeRadialHeatFactor
  have h : (fun i : Fin k ↦ (0:V[k]) i/T) = 0 := by funext i; simp
  rw [h,ginibreOrbitalRealIntegral_zero_right]
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,
    Finset.prod_const_one,mul_one,crossoverConeWeylRatio_zero,one_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem crossoverConeContinuousRadialHeatKernel_identity_le_return {k : ℕ} {T : ℝ}
    (hT : 0<T) (x : V[k]) :
    crossoverConeContinuousRadialHeatKernel T 0 x ≤ crossoverConeContinuousRadialHeatKernel T (0:V[k]) 0 := by
  rw [crossoverConeContinuousRadialHeatKernel_identity_factor]
  have hKernel : 0 ≤ crossoverConeContinuousRadialHeatKernel T (0:V[k]) 0 := by
    rw [crossoverConeContinuousRadialHeatKernel_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
      (mul_nonneg (ginibreWeylGaussianMass_pos k).le (pow_nonneg hT.le _))) (Real.exp_nonneg _)
  apply mul_le_of_le_one_right hKernel
  apply (div_le_iff₀ (crossoverConeWeylRatio_pos x)).mpr
  rw [one_mul]
  refine (Finset.prod_le_one₀ (fun _ _ ↦ Real.exp_nonneg _) (fun i _ ↦ ?_)).trans
    (one_le_crossoverConeWeylRatio x)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem crossoverConeSortedLogSpectrum_one (k : ℕ) :
    crossoverConeSortedLogSpectrum (1:M[k]) = 0 := by
  have hC : ((1:M[k]).charpoly).roots =
      Finset.univ.val.map (fun _ : Fin k ↦ (1:ℂ)) := by
    let a (_ : Fin k) : ℂ := 1
    have hI : (1:M[k]) = Matrix.diagonal a := by simp [a]
    rw [hI,Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton]
      rfl
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Polynomial.X_sub_C_ne_zero (a i))
  have hL : (((1:M[k]).charpoly).roots.map (fun z ↦ Real.log z.re)).sort (·≤·) =
      List.ofFn (0:V[k]) := by
    rw [hC,Multiset.map_map]
    simp only [Function.comp_apply,Complex.one_re,Real.log_one,Fin.univ_val_map,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
    exact (monotone_const : Monotone (0:V[k])).sortedLE_ofFn
  funext i
  unfold crossoverConeSortedLogSpectrum
  rw [hL,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

theorem crossoverConeIdentityHeatDensity_one {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverConeIdentityHeatDensity k T 1 =
      ENNReal.ofReal ((Real.sqrt (2*Real.pi*T))⁻¹ ^ ((k+1)*(k+1)) *
        Real.exp (-T*ginibreWeylZeroEnergy (k+1)/2)) := by
  unfold crossoverConeIdentityHeatDensity
  rw [crossoverConeSortedLogSpectrum_one,← crossoverConeContinuousRadialHeatKernel_zero_frobenius hT]
  let c := crossoverConeRadialVolumeScale (k+1)
  have hc : 0 < c := by unfold c crossoverConeRadialVolumeScale; exact div_pos (by positivity) (ginibreWeylGaussianMass_pos _)
  change (ENNReal.ofReal c)⁻¹*ENNReal.ofReal _ = ENNReal.ofReal (_/c)
  rw [← ENNReal.ofReal_inv_of_pos hc,← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),div_eq_inv_mul]

theorem crossoverConeHeatTransitionDensity_le_return {T : ℝ} (hT : 0<T)
    (k : ℕ) (P : P[k+1]) (Q : M[k+1]) :
    crossoverConeHeatTransitionDensity k T P Q ≤ crossoverConeIdentityHeatDensity k T 1 := by
  unfold crossoverConeHeatTransitionDensity crossoverConeIdentityHeatDensity
  rw [crossoverConeSortedLogSpectrum_one]
  gcongr
  exact crossoverConeContinuousRadialHeatKernel_identity_le_return hT _

end NHBandPoisson
