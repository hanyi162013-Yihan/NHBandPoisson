module

public import NHBandPoisson.GinibreOrbitalRealHCIZ
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! The orbital trace with complex diagonal sources can be differentiated under normalized Haar measure. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set Metric Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => ComplexUnitary I

def ginibreOrbitalComplexIntegral (a x : I → ℂ) : ℂ :=
  ∫ u, Complex.exp (ginibrePairedOrbitalExponent a x u) ∂complexUnitaryHaar I

theorem ginibrePairedOrbitalExponent_eq_sum (a x : I → ℂ) (u : U) :
    ginibrePairedOrbitalExponent a x u =
      ∑ j, ∑ i, (a i*x j)*((‖u.val i j‖^2:ℝ):ℂ) := by
  unfold ginibrePairedOrbitalExponent
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.ofReal_pow]
  have h : star (u.val i j)*u.val i j=(‖u.val i j‖:ℂ)^2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [← h]
  ring

theorem ginibreOrbitalComplexIntegral_ofReal (a x : I → ℝ) :
    ginibreOrbitalComplexIntegral (fun i ↦ (a i:ℂ)) (fun i ↦ (x i:ℂ)) =
      (ginibreOrbitalRealIntegral a x:ℂ) := by
  have h (u : U) : ginibrePairedOrbitalExponent (fun i ↦ (a i:ℂ)) (fun i ↦ (x i:ℂ)) u =
      ((∑ j, ∑ i, (a i*x j)*‖u.val i j‖^2:ℝ):ℂ) := by
    rw [ginibrePairedOrbitalExponent_eq_sum]
    push_cast
    rfl
  unfold ginibreOrbitalComplexIntegral ginibreOrbitalRealIntegral ginibreOrbitalRealWeight
  simp_rw [h,Complex.ofReal_re,← Complex.ofReal_exp]
  exact integral_ofReal

theorem differentiable_ginibreOrbitalComplexIntegral_path
    (a x aa xx : ℂ → I → ℂ)
    (ha : ∀ t i, HasDerivAt (fun s ↦ a s i) (aa t i) t)
    (hx : ∀ t j, HasDerivAt (fun s ↦ x s j) (xx t j) t)
    (haa : ∀ i, Continuous (fun s ↦ aa s i))
    (hxx : ∀ j, Continuous (fun s ↦ xx s j)) :
    Differentiable ℂ (fun t ↦ ginibreOrbitalComplexIntegral (a t) (x t)) := by
  let c (i j : I) (u : U) : ℂ := ((‖u.val i j‖^2:ℝ):ℂ)
  let E (t : ℂ) (u : U) := ∑ j, ∑ i, (a t i*x t j)*c i j u
  let D (t : ℂ) (u : U) := ∑ j, ∑ i, (aa t i*x t j+a t i*xx t j)*c i j u
  let F (t : ℂ) (u : U) := Complex.exp (E t u)
  let G (t : ℂ) (u : U) := Complex.exp (E t u)*D t u
  have hcv : Continuous (fun u : U ↦ u.val) := continuous_subtype_val
  have hc (i j : I) : Continuous (c i j) := by
    unfold c
    exact Complex.continuous_ofReal.comp
      ((((continuous_apply j).comp ((continuous_apply i).comp hcv)).norm).pow 2)
  have hca (i : I) : Continuous (fun s ↦ a s i) :=
    continuous_iff_continuousAt.mpr fun t ↦ (ha t i).continuousAt
  have hcx (j : I) : Continuous (fun s ↦ x s j) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx t j).continuousAt
  have hE : Continuous (Function.uncurry E) := by
    change Continuous (fun p : ℂ × U ↦ ∑ j, ∑ i, (a p.1 i*x p.1 j)*c i j p.2)
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦
      (((hca i).comp continuous_fst).mul ((hcx j).comp continuous_fst)).mul ((hc i j).comp continuous_snd)
  have hD : Continuous (Function.uncurry D) := by
    change Continuous (fun p : ℂ × U ↦ ∑ j, ∑ i,
      (aa p.1 i*x p.1 j+a p.1 i*xx p.1 j)*c i j p.2)
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦
      ((((haa i).comp continuous_fst).mul ((hcx j).comp continuous_fst)).add
        (((hca i).comp continuous_fst).mul ((hxx j).comp continuous_fst))).mul
          ((hc i j).comp continuous_snd)
  have hF : Continuous (Function.uncurry F) := Complex.continuous_exp.comp hE
  have hG : Continuous (Function.uncurry G) := hF.mul hD
  have hDer (t : ℂ) (u : U) : HasDerivAt (F · u) (G t u) t := by
    have h : HasDerivAt (E · u) (D t u) t := by
      unfold E D
      apply HasDerivAt.fun_sum
      intro j _
      apply HasDerivAt.fun_sum
      intro i _
      simpa [mul_comm,add_comm,mul_left_comm] using ((ha t i).fun_mul (hx t j)).mul_const (c i j u)
    exact h.cexp
  have hEq : (fun t ↦ ginibreOrbitalComplexIntegral (a t) (x t)) =
      fun t ↦ ∫ u, F t u ∂complexUnitaryHaar I := by
    funext t
    unfold ginibreOrbitalComplexIntegral
    simp_rw [ginibrePairedOrbitalExponent_eq_sum]
    rfl
  rw [hEq]
  intro t
  have hCompact : IsCompact (closedBall t 1 ×ˢ (univ : Set U)) :=
    (isCompact_closedBall t 1).prod isCompact_univ
  obtain ⟨B,hB⟩ := (hCompact.image hG.norm).bddAbove
  have hBound (s : ℂ) (hs : s ∈ ball t 1) (u : U) : ‖G s u‖ ≤ B :=
    hB ⟨(s,u),⟨ball_subset_closedBall hs,mem_univ _⟩,rfl⟩
  have hFAt (s : ℂ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hGAt : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=complexUnitaryHaar I)
    (ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun s ↦ (hFAt s).aestronglyMeasurable)
    ((hFAt t).integrable_of_hasCompactSupport isClosed_closure.isCompact) hGAt.aestronglyMeasurable
    (Eventually.of_forall fun u s hs ↦ hBound s hs u) (integrable_const B)
    (Eventually.of_forall fun u s _ ↦ hDer s u)).2.differentiableAt

end NHBandPoisson
