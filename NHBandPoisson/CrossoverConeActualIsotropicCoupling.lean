module

public import NHBandPoisson.CrossoverConeActualIsotropicSecondMoments
public import NHBandPoisson.CrossoverConeFactorFirstMoment

/-! Matching Gram drift and coupled mean-square errors give the full
increment estimates for the actual and isotropic factor products. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)

set_option maxHeartbeats 5400000 in
theorem exists_crossoverConeActualIsotropicFactorCoupling (k : ℕ) :
    ∃ r > 0, ∃ (ν : ℝ → ProbabilityMeasure Z[k+1]) (δ : ℝ → ℝ), ∃ C ≥ 0,
      (∀ {t : ℝ}, 0 < t → (ν t).map Prod.fst = crossoverFreeWeylClippedFactorLaw k t r) ∧
      (∀ {t : ℝ} (ht : 0 < t), (ν t).map Prod.snd = crossoverConeIsotropicGaussianFactorLaw k ht) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), CrossoverConeFactorCouplingMoments (ν t) (C*t) (δ t)) ∧
      Tendsto (fun t ↦ δ t/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,ν,B,hB,hLeft,hRight,hShape,hMom,hS⟩ :=
    exists_crossoverConeActualIsotropicFactorCoupling_second_moments k
  let F := crossoverConeFrobeniusCoordinates (k+1)
  let P (t : ℝ) := (ν t : Measure Z[k+1])
  let G₁ (p : Z[k+1]) := crossoverConeFrobeniusGramDisplacement p.1
  let G₂ (p : Z[k+1]) := crossoverConeFrobeniusGramDisplacement p.2
  let L (t : ℝ) := ∫ p, G₁ p ∂P t
  let R (t : ℝ) := ∫ p, G₂ p ∂P t
  let A₁ (t : ℝ) := ∫ p : Z[k+1], F (p.1-1) ∂P t
  let A₂ (t : ℝ) := ∫ p : Z[k+1], F (p.2-1) ∂P t
  let D (t : ℝ) := ∫ p : Z[k+1], F (p.1-p.2) ∂P t
  let e (t : ℝ) := crossoverConeFactorCouplingSquareError (ν t)
  let m : E[k+1] := (((k+1:ℕ):ℝ)/2) • F 1
  let δ (t : ℝ) := ‖D t‖+e t
  let C := ‖m‖+1+B
  have hC : 0 ≤ C := by unfold C; positivity
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin (s := Ioi (0:ℝ))
  have hGm := measurable_crossoverConeFrobeniusGramDisplacement (k+1)
  have hGL (t : ℝ) (h : CrossoverConeFactorDisplacementSecondMoments (ν t) (B*t) (B*t) (e t)) :
      Integrable G₁ (P t) := integrable_crossoverConeFrobeniusGramDisplacement_of_memLp (P t)
    Prod.fst measurable_fst h.left_memLp
  have hGR (t : ℝ) (h : CrossoverConeFactorDisplacementSecondMoments (ν t) (B*t) (B*t) (e t)) :
      Integrable G₂ (P t) := integrable_crossoverConeFrobeniusGramDisplacement_of_memLp (P t)
    Prod.snd measurable_snd h.right_memLp
  have hLP {t : ℝ} (ht : 0 < t) : (P t).map Prod.fst =
      (crossoverFreeWeylClippedFactorLaw k t r : Measure M[k+1]) :=
    congrArg Subtype.val (hLeft ht)
  have hRP {t : ℝ} (ht : 0 < t) : (P t).map Prod.snd =
      (crossoverConeIsotropicGaussianFactorLaw k ht : Measure M[k+1]) :=
    congrArg Subtype.val (hRight ht)
  have hL : Tendsto (fun t ↦ t⁻¹ • L t) (𝓝[>] (0:ℝ)) (𝓝 m) := by
    have hI : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (crossoverConeFrobeniusGramDisplacement (k := k+1))
        (crossoverFreeWeylClippedFactorLaw k t r : Measure M[k+1]) := by
      filter_upwards [hPos,hMom] with t ht hMt
      rw [← hLP ht,integrable_map_measure hGm.aestronglyMeasurable measurable_fst.aemeasurable]
      exact hGL t hMt
    refine (tendsto_integral_crossoverFreeWeylClippedFactorLaw_frobenius_gram_drift k hr hI).congr' ?_
    filter_upwards [hPos] with t ht
    have h := integral_map (μ := P t) measurable_fst.aemeasurable hGm.aestronglyMeasurable
    rw [hLP ht] at h
    rw [h]
  have hR : Tendsto (fun t ↦ t⁻¹ • R t) (𝓝[>] (0:ℝ)) (𝓝 m) := by
    refine (tendsto_const_nhds (x := m)).congr' ?_
    filter_upwards [hPos] with t ht
    have h := integral_map (μ := P t) measurable_snd.aemeasurable hGm.aestronglyMeasurable
    rw [hRP ht] at h
    change (∫ A, crossoverConeFrobeniusGramDisplacement A
      ∂(crossoverConeIsotropicGaussianFactorLaw k ht : Measure M[k+1])) = R t at h
    rw [← h,(integrable_and_integral_crossoverConeIsotropicGaussianFactorLaw_frobenius_gram_drift k ht).2]
    unfold m
    rw [smul_smul]
    congr 1
    field_simp [ht.ne']
  have hGzero : Tendsto (fun t ↦ ‖t⁻¹ • (L t-R t)‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [smul_sub,sub_self,norm_zero] using (hL.sub hR).norm
  have hLBound := hL.norm.eventually_lt_const (lt_add_one ‖m‖)
  have hRBound := hR.norm.eventually_lt_const (lt_add_one ‖m‖)
  have hNorm {t : ℝ} (ht : 0 < t) (x : E[k+1]) : ‖t⁻¹ • x‖ = ‖x‖/t := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),div_eq_inv_mul]
  have hE₀ (t : ℝ) : 0 ≤ e t := integral_nonneg fun _ ↦ sq_nonneg _
  have hMeanZero : Tendsto (fun t ↦ ‖D t‖/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hSqrt : Tendsto (fun t ↦ Real.sqrt (e t/t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp hS
    have hu := hGzero.add (hSqrt.const_mul (2*Real.sqrt B))
    simp only [mul_zero,add_zero] at hu
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [hPos] with t ht
      exact div_nonneg (norm_nonneg _) ht.le
    · filter_upwards [hPos,hMom] with t ht hMt
      have hSh := hShape ht
      have hLo : ∀ᵐ p ∂P t, p.1.IsLowerTriangular ∧ p.2.IsLowerTriangular :=
        hSh.mono fun _ hp ↦ ⟨hp.1.1,hp.2.1⟩
      have hDi : ∀ᵐ p ∂P t, (∀ i, star (p.1 i i)=p.1 i i) ∧ (∀ i, star (p.2 i i)=p.2 i i) :=
        hSh.mono fun _ hp ↦ ⟨hp.1.2,hp.2.2⟩
      have hEq (p : Z[k+1]) : G₁ p-G₂ p = F (p.1*p.1ᴴ-p.2*p.2ᴴ) := by
        unfold G₁ G₂ crossoverConeFrobeniusGramDisplacement
        rw [← map_sub]
        congr 1
        abel
      have hGL₀ := hGL t hMt
      have hGR₀ := hGR t hMt
      have hG : Integrable (fun p : Z[k+1] ↦ F (p.1*p.1ᴴ-p.2*p.2ᴴ)) (P t) :=
        (hGL₀.sub hGR₀).congr (ae_of_all _ hEq)
      have hMean := norm_integral_crossoverConeFactor_difference_le_of_gram_mean (ν t) hLo hDi
        hMt.left_memLp hMt.right_memLp hG
      have hInt : (∫ p : Z[k+1], F (p.1*p.1ᴴ-p.2*p.2ᴴ) ∂P t) = L t-R t := by
        calc
          _ = ∫ p, (G₁-G₂) p ∂P t :=
            integral_congr_ae (ae_of_all _ fun p ↦ (hEq p).symm)
          _ = _ := integral_sub hGL₀ hGR₀
      change ‖D t‖ ≤ ‖∫ p : Z[k+1], F (p.1*p.1ᴴ-p.2*p.2ᴴ) ∂P t‖ +
        (Real.sqrt (∫ p : Z[k+1], ‖p.1-1‖^2 ∂P t) +
         Real.sqrt (∫ p : Z[k+1], ‖p.2-1‖^2 ∂P t))*Real.sqrt (e t) at hMean
      rw [hInt] at hMean
      have ha := Real.sqrt_le_sqrt hMt.left_square
      have hb := Real.sqrt_le_sqrt hMt.right_square
      calc
        _ ≤ (‖L t-R t‖+(Real.sqrt (B*t)+Real.sqrt (B*t))*Real.sqrt (e t))/t := by
          apply div_le_div_of_nonneg_right _ ht.le
          exact hMean.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (add_le_add ha hb) (Real.sqrt_nonneg _)))
        _ = _ := by
          rw [hNorm ht (L t-R t),Real.sqrt_mul hB,Real.sqrt_div (hE₀ t)]
          have hSq : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.le
          have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
          field_simp [ht.ne',hs]
          linear_combination (2*Real.sqrt B*Real.sqrt (e t))*hSq
  refine ⟨r,hr,ν,δ,C,hC,hLeft,hRight,?_,?_⟩
  · filter_upwards [hPos,hMom,hLBound,hRBound] with t ht hMt hl hr
    have hSh := hShape ht
    have h1 : ‖A₁ t‖ ≤ ‖L t‖+B*t :=
      (norm_integral_crossoverConeFactor_displacement_le_of_gram_mean (P t) Prod.fst measurable_fst
        (hSh.mono fun _ hp ↦ hp.1.1) (hSh.mono fun _ hp ↦ hp.1.2) hMt.left_memLp).trans
        (add_le_add le_rfl hMt.left_square)
    have h2 : ‖A₂ t‖ ≤ ‖R t‖+B*t :=
      (norm_integral_crossoverConeFactor_displacement_le_of_gram_mean (P t) Prod.snd measurable_snd
        (hSh.mono fun _ hp ↦ hp.2.1) (hSh.mono fun _ hp ↦ hp.2.2) hMt.right_memLp).trans
        (add_le_add le_rfl hMt.right_square)
    have hLt : ‖L t‖ ≤ (‖m‖+1)*t := (div_le_iff₀ ht).mp ((hNorm ht (L t)).symm ▸ hl.le)
    have hRt : ‖R t‖ ≤ (‖m‖+1)*t := (div_le_iff₀ ht).mp ((hNorm ht (R t)).symm ▸ hr.le)
    have hBC : B*t ≤ C*t := by apply mul_le_mul_of_nonneg_right _ ht.le; unfold C; linarith [norm_nonneg m]
    refine ⟨mul_nonneg hC ht.le,add_nonneg (norm_nonneg _) (hE₀ t),hMt.left_memLp,hMt.right_memLp,hMt.diff_memLp,?_,?_,?_,?_,?_,?_⟩
    · change ‖A₁ t‖ ≤ C*t
      unfold C
      linarith only [h1,hLt]
    · change ‖A₂ t‖ ≤ C*t
      unfold C
      linarith only [h2,hRt]
    · exact le_add_of_nonneg_right (hE₀ t)
    · exact hMt.left_square.trans hBC
    · exact hMt.right_square.trans hBC
    · exact hMt.diff_square.trans (le_add_of_nonneg_left (norm_nonneg _))
  · simpa only [δ,add_div,add_zero] using hMeanZero.add hS

end NHBandPoisson
