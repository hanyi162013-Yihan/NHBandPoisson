module

public import NHBandPoisson.GinibreHeatLeadingGaussian
public import NHBandPoisson.GinibreDenseCoareaConstant
public import NHBandPoisson.GinibreFlatCompactAsymptotic

/-! The real scale of the Hermite moment determinant agrees with
probability Haar volume in the orthonormal exponential coordinates. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def ginibreHeatHermiteRowScale (t : ℝ) (m : ℕ) : ℝ :=
  (Real.sqrt (2*Real.pi)/Real.sqrt t)*(((Real.sqrt t)^m)⁻¹)^2

def ginibreHeatGaussianPrefactor (k : ℕ) (t : ℝ) : ℝ :=
  (∏ i : Fin k, ginibreHeatHermiteRowScale t i.val)/(∏ j : Fin k, (j.val.factorial:ℝ))

theorem ginibreHeatHermiteRowScale_pos (t : ℝ) (ht : 0<t) (m : ℕ) :
    0<ginibreHeatHermiteRowScale t m := by
  unfold ginibreHeatHermiteRowScale
  positivity

theorem ginibreHeatGaussianPrefactor_pos (k : ℕ) (t : ℝ) (ht : 0<t) :
    0<ginibreHeatGaussianPrefactor k t := by
  unfold ginibreHeatGaussianPrefactor
  exact div_pos (Finset.prod_pos (fun i _ ↦ ginibreHeatHermiteRowScale_pos t ht i.val))
    (Finset.prod_pos (fun i _ ↦ by exact_mod_cast i.val.factorial_pos))

theorem ginibreHeatHermiteRowFactor_eq (t : ℝ) (m : ℕ) :
    ginibreHeatHermiteRowFactor t m = Complex.I^m*(ginibreHeatHermiteRowScale t m:ℂ) := by
  unfold ginibreHeatHermiteRowFactor ginibreHeatHermiteRowScale
  push_cast
  ac_rfl

theorem prod_ginibreHeatHermiteRowFactor (k : ℕ) (t : ℝ) :
    (∏ i : Fin k, ginibreHeatHermiteRowFactor t i.val) =
      (∏ _ : FlagLowerEntry k, Complex.I) *
        ((∏ j : Fin k, (j.val.factorial:ℝ)):ℂ) * (ginibreHeatGaussianPrefactor k t:ℂ) := by
  have hN : (∏ j : Fin k, (j.val.factorial:ℝ)) ≠ 0 :=
    (Finset.prod_pos (fun i _ ↦ by exact_mod_cast i.val.factorial_pos)).ne'
  have hI : (∏ i : Fin k, Complex.I^i.val)=(∏ _ : FlagLowerEntry k, Complex.I) := by
    rw [Finset.prod_const,Finset.card_univ,card_ginibreFlagLowerEntry,ginibreTriangularDimension,
      ← Finset.prod_pow_eq_pow_sum]
  simp_rw [ginibreHeatHermiteRowFactor_eq]
  rw [Finset.prod_mul_distrib,hI,ginibreHeatGaussianPrefactor,Complex.ofReal_div,
    ← Complex.ofReal_prod,mul_assoc]
  let N := (∏ j : Fin k, (j.val.factorial:ℝ))
  let R := (∏ i : Fin k, ginibreHeatHermiteRowScale t i.val)
  have hNcast : (N:ℂ) = ∏ j : Fin k, ((j.val.factorial:ℝ):ℂ) := by
    unfold N
    exact Complex.ofReal_prod Finset.univ (fun j : Fin k ↦ (j.val.factorial:ℝ))
  rw [← hNcast]
  change (∏ _ : FlagLowerEntry k, Complex.I)*(R:ℂ) =
    (∏ _ : FlagLowerEntry k, Complex.I)*((N:ℂ)*((R:ℂ)/(N:ℂ)))
  have hNC : (N:ℂ) ≠ 0 := fun he ↦ hN (Complex.ofReal_injective
    (he.trans Complex.ofReal_zero.symm))
  rw [mul_comm (N:ℂ),div_mul_cancel₀ _ hNC]

theorem ginibreHeatGaussianPrefactor_eq_haarVolume (k : ℕ) (t : ℝ) (ht : 0<t) :
    ginibreHeatGaussianPrefactor k t =
      (ginibreFlatCompactVolumeConstant k*(2*Real.pi*t)^((k:ℝ)^2/2))⁻¹ := by
  let r := Real.sqrt t
  let B := Real.sqrt (2*Real.pi)/r
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hB : 0<B := by dsimp [B]; positivity
  have hN : 0 < ∏ j : Fin k, (j.val.factorial:ℝ) :=
    Finset.prod_pos (fun i _ ↦ by exact_mod_cast i.val.factorial_pos)
  have hFC : 0<ginibreFlatCompactVolumeConstant k := by
    unfold ginibreFlatCompactVolumeConstant
    positivity
  have hBase : 0<2*Real.pi*t := by positivity
  have hRef : 0<(ginibreFlatCompactVolumeConstant k*(2*Real.pi*t)^((k:ℝ)^2/2))⁻¹ :=
    inv_pos.mpr (mul_pos hFC (Real.rpow_pos_of_pos hBase _))
  apply Real.log_injOn_pos (ginibreHeatGaussianPrefactor_pos k t ht) hRef
  have hLogRow (m : ℕ) : Real.log (ginibreHeatHermiteRowScale t m) =
      Real.log B-2*(m:ℝ)*Real.log r := by
    change Real.log (B*((r^m)⁻¹)^2) = _
    rw [Real.log_mul hB.ne' (by positivity),Real.log_pow,Real.log_inv,Real.log_pow]
    norm_num
    ring
  have hLogN : Real.log (∏ j : Fin k, (j.val.factorial:ℝ)) = ginibreFlatLogFactorialConstant k := by
    rw [Real.log_prod (fun j _ ↦ by exact_mod_cast j.val.factorial_ne_zero)]
    unfold ginibreFlatLogFactorialConstant
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.log (j.factorial:ℝ))]
  have hLogB : Real.log B = Real.log (2*Real.pi)/2-Real.log t/2 := by
    unfold B r
    rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),Real.log_sqrt ht.le]
  have hLogR : Real.log r=Real.log t/2 := Real.log_sqrt ht.le
  have hSum (s : ℝ) : (∑ j : Fin k, 2*(j.val:ℝ)*s) =
      2*(ginibreTriangularDimension k:ℝ)*s := by
    unfold ginibreTriangularDimension
    push_cast
    rw [← Finset.sum_mul,← Finset.mul_sum]
  have hdim : 2*(ginibreTriangularDimension k:ℝ)+(k:ℝ)=(k:ℝ)^2 := by
    have h := two_mul_ginibreTriangularDimension_add k
    exact_mod_cast (by simpa only [pow_two] using h : 2*ginibreTriangularDimension k+k=k^2)
  unfold ginibreHeatGaussianPrefactor
  rw [Real.log_div (by
    exact (Finset.prod_pos (fun i _ ↦ ginibreHeatHermiteRowScale_pos t ht i.val)).ne') hN.ne',
    hLogN,Real.log_prod (fun i _ ↦ (ginibreHeatHermiteRowScale_pos t ht i.val).ne')]
  simp_rw [hLogRow,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,hSum,hLogB,hLogR]
  have hLogRef : Real.log ((ginibreFlatCompactVolumeConstant k*
      (2*Real.pi*t)^((k:ℝ)^2/2))⁻¹) =
      -(Real.log (ginibreFlatCompactVolumeConstant k) +
        (k:ℝ)^2/2*(Real.log (2*Real.pi)+Real.log t)) := by
    rw [Real.log_inv,Real.log_mul hFC.ne' (Real.rpow_pos_of_pos hBase _).ne',
      Real.log_rpow hBase,Real.log_mul (show 2*Real.pi≠0 by positivity) ht.ne']
  rw [hLogRef]
  unfold ginibreFlatCompactVolumeConstant
  rw [Real.log_exp]
  have hdimLog := congrArg (fun a : ℝ ↦ a*Real.log t) hdim
  nlinarith [hdimLog]

end NHBandPoisson
