module

public import NHBandPoisson.GaussianBoundedCovarianceMoments
public import Mathlib.Analysis.Convex.Integral

/-! A finite maximum of bounded-variance Gaussian linear readouts
has an expected size of order the square root of the log count. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

variable {I T : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

theorem integral_gaussian_max_abs_linear_le {v σ : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef)
    (s : Finset T) (hs : s.Nonempty) (L : T → E →L[ℝ] ℝ)
    (hVar : ∀ i∈s, (v:ℝ)*‖L i‖^2≤σ) {t : ℝ} (ht : 0<t) :
    let μ := multivariateGaussian (0:E) S
    let F (x : E) := s.sup' hs (fun i ↦ |L i x|)
    Integrable F μ ∧ (∫ x, F x ∂μ)≤Real.log (2*(s.card:ℝ))/t+(σ:ℝ)*t/2 := by
  intro μ F
  have hF : Continuous F := Continuous.finset_sup'_apply hs (fun i _ ↦ (L i).continuous.abs)
  have hF₀ (x : E) : 0≤F x := by
    obtain ⟨i,hi⟩ := hs
    exact (abs_nonneg _).trans (Finset.le_sup' (f:=fun j ↦ |L j x|) hi)
  let G (x : E) := ∑ i∈s, (Real.exp (t*L i x)+Real.exp (-t*L i x))
  have hExp (x : E) : Real.exp (t*F x)≤G x := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ |L j x|)
    change F x=|L i x| at he
    rw [he]
    refine le_trans ?_ (Finset.single_le_sum (f:=fun i ↦
      Real.exp (t*L i x)+Real.exp (-t*L i x)) (fun j _ ↦ by positivity) hi)
    rcases le_or_gt 0 (L i x) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · simp only [abs_of_neg h,mul_neg,neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hMG (i : T) (hi : i∈s) :=
    hasSubgaussianMGF_multivariateGaussian_dual_of_covariance_bound hS hCov (L i) (hVar i hi)
  have hTerms (i : T) (hi : i∈s) :
      Integrable (fun x ↦ Real.exp (t*L i x)+Real.exp (-t*L i x)) μ :=
    ((hMG i hi).integrable_exp_mul t).add ((hMG i hi).integrable_exp_mul (-t))
  have hG : Integrable G μ := integrable_finsetSum _ hTerms
  have htF : Continuous (fun x : E ↦ t*F x) := hF.const_mul t
  have hFi : Integrable F μ := (hG.const_mul t⁻¹).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hF₀ x),← div_eq_inv_mul,le_div_iff₀ ht,mul_comm (F x)]
      exact (le_add_of_nonneg_right zero_le_one |>.trans (Real.add_one_le_exp _)).trans (hExp x))
  have hEi : Integrable (fun x ↦ Real.exp (t*F x)) μ :=
    hG.mono' (Real.continuous_exp.comp htF).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hExp x)
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ fun x ↦ Set.mem_univ (t*F x)) (hFi.const_mul t) hEi
  rw [integral_const_mul] at hJ
  have hMean : (∫ x, G x ∂μ)≤(2*(s.card:ℝ))*Real.exp ((σ:ℝ)*t^2/2) := by
    unfold G
    rw [integral_finsetSum _ hTerms]
    calc
      _ ≤ ∑ i∈s, (2*Real.exp ((σ:ℝ)*t^2/2)) := by
        apply Finset.sum_le_sum
        intro i hi
        have ha : Integrable (fun x ↦ Real.exp (t*L i x)) μ := (hMG i hi).integrable_exp_mul t
        have hb : Integrable (fun x ↦ Real.exp (-t*L i x)) μ := (hMG i hi).integrable_exp_mul (-t)
        rw [integral_add ha hb]
        have h₁ := (hMG i hi).mgf_le t
        have h₂ := (hMG i hi).mgf_le (-t)
        rw [mgf,neg_sq] at h₂
        rw [mgf] at h₁
        linarith only [h₁,h₂]
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  have h := hJ.trans ((integral_mono hEi hG hExp).trans hMean)
  have hN : 0<2*(s.card:ℝ) := mul_pos (by norm_num) (by exact_mod_cast hs.card_pos)
  have hLog := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (Real.exp_pos _))
    (Set.mem_Ioi.mpr (mul_pos hN (Real.exp_pos _))) h
  rw [Real.log_exp,Real.log_mul hN.ne' (Real.exp_pos _).ne',Real.log_exp] at hLog
  refine ⟨hFi,((le_div_iff₀ ht).mpr (mul_comm t (∫ x, F x ∂μ) ▸ hLog)).trans_eq ?_⟩
  rw [add_div]
  congr 1
  field_simp

end NHBandPoisson
