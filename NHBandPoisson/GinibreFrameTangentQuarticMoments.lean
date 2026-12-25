module

public import NHBandPoisson.GinibreFrameTangentEighthMoment

/-! Summing entrywise fourth powers before taking moments gives the
extensive scale L/W² for the tangent quartic. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integral_abs_pow_multivariateGaussian_coordinate_le (p : ℕ)
    {v : ℝ≥0} (hv : 0<v) {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hCov : ((v:ℝ) • 1-S).PosSemidef) (i : I) :
    let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
    Integrable (fun x ↦ |x i|^(2*p)) μ ∧
      (∫ x, |x i|^(2*p) ∂μ)≤2*((2*p).factorial:ℝ)*Real.exp (1/2)*(v:ℝ)^p := by
  intro μ
  let L := EuclideanSpace.proj (𝕜:=ℝ) i
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖x i‖≤‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  let σ := Real.sqrt (v:ℝ)
  have hσ : 0<σ := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hB : (v:ℝ)*‖L‖^2≤σ^2 := by
    rw [Real.sq_sqrt v.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hL 2) v.coe_nonneg).trans_eq (by ring)
  have h := integral_abs_pow_multivariateGaussian_dual_le hS hCov L hσ hB (2*p)
  change Integrable (fun x ↦ |x i|^(2*p)) μ ∧
    (∫ x, |x i|^(2*p) ∂μ)≤2*((2*p).factorial:ℝ)*Real.exp (1/2)*σ^(2*p) at h
  rw [pow_mul σ 2 p,show σ^2=(v:ℝ) from Real.sq_sqrt v.coe_nonneg] at h
  exact h

theorem integral_pow_sum_fourth_multivariateGaussian_le (p : ℕ)
    {v : ℝ≥0} (hv : 0<v) {S : Matrix I I ℝ} (hS : S.PosSemidef) (hCov : ((v:ℝ) • 1-S).PosSemidef) :
    let μ := multivariateGaussian (0:EuclideanSpace ℝ I) S
    let Q (x : EuclideanSpace ℝ I) := (∑ i, (x i)^4)^(p+1)
    Integrable Q μ ∧ (∫ x, Q x ∂μ)≤
      2*((4*(p+1)).factorial:ℝ)*Real.exp (1/2)*((Fintype.card I:ℝ)*(v:ℝ)^2)^(p+1) := by
  intro μ Q
  let c := 2*((4*(p+1)).factorial:ℝ)*Real.exp (1/2)*(v:ℝ)^(2*(p+1))
  let d := (Fintype.card I:ℝ)
  let H (x : EuclideanSpace ℝ I) := d^p*∑ i, ((x i)^4)^(p+1)
  have hCoord (i : I) : Integrable (fun x : EuclideanSpace ℝ I ↦ ((x i)^4)^(p+1)) μ ∧
      (∫ x : EuclideanSpace ℝ I, ((x i)^4)^(p+1) ∂μ)≤c := by
    have h := integral_abs_pow_multivariateGaussian_coordinate_le (2*(p+1)) hv hS hCov i
    dsimp only at h
    have he (x : EuclideanSpace ℝ I) : |x i|^(2*(2*(p+1)))=((x i)^4)^(p+1) := by
      have h₄ : |x i|^4=(x i)^4 := by
        rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
      rw [← Nat.mul_assoc,show (2:ℕ)*2=4 by decide,pow_mul,h₄]
    simp_rw [he] at h
    rw [← Nat.mul_assoc,show (2:ℕ)*2=4 by decide] at h
    exact h
  have hDom (x : EuclideanSpace ℝ I) : Q x≤H x := by
    simpa only [Q,H,d,Finset.card_univ] using
      (pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=fun i : I ↦ (x i)^4)
        (fun _ _ ↦ by positivity) p)
  have hHi : Integrable H μ := (integrable_finsetSum _ fun i _ ↦ (hCoord i).1).const_mul _
  have hQm : Measurable Q :=
    (Finset.measurable_fun_sum _ fun i _ ↦
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable).pow_const 4).pow_const (p+1)
  have hQi : Integrable Q μ := hHi.mono' hQm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (by unfold Q; positivity)]
    exact hDom x)
  refine ⟨hQi,(integral_mono hQi hHi hDom).trans ?_⟩
  unfold H
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hCoord i).1)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ (hCoord i).2)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold c
  rw [mul_pow,← pow_mul,pow_succ (Fintype.card I:ℝ) p]
  unfold d
  ring

theorem exists_integral_pow_ginibreFrameTangentQuartic_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ n : ℕ,
      let μ := ginibrePositiveFrameTangentGaussian k n q W
      let Q (x : GinibreHermitianComponent k → RingIncrements (n+1)) :=
        (∑ i : Fin (n+1) × GinibreHermitianComponent k, (ginibreFrameTangentCoordinates x i)^4)^(p+1)
      Integrable Q μ ∧ (∫ x, Q x ∂μ)≤C*((n+1:ℝ)/W^2)^(p+1) := by
  obtain ⟨D,hD,hCov⟩ := exists_ginibreFrameTangentCoordinates_covariance_bound hδ hδ'
  let d := (Fintype.card (GinibreHermitianComponent k):ℝ)
  let C := 2*((4*(p+1)).factorial:ℝ)*Real.exp (1/2)
  refine ⟨C*((1+d)*D^2)^(p+1),by unfold C d; positivity,?_⟩
  intro q W hq hBulk hW n μ Q
  obtain ⟨S,hS,hSD,hLaw⟩ := hCov k n hq hBulk hW
  have hV : 0<(D/W).toNNReal := Real.toNNReal_pos.mpr (div_pos hD hW)
  have h := integral_pow_sum_fourth_multivariateGaussian_le p hV hS hSD
  dsimp only at h
  let P := Fin (n+1) × GinibreHermitianComponent k
  let F (y : EuclideanSpace ℝ P) := (∑ i, (y i)^4)^(p+1)
  let R := ginibreFrameTangentCoordinates (k:=k) (n:=n)
  have hF : Integrable F (μ.map R) := by rw [hLaw]; exact h.1
  have hR : Measurable R := measurable_ginibreFrameTangentCoordinates
  refine ⟨hF.comp_measurable hR,?_⟩
  change (∫ x, F (R x) ∂μ)≤_
  rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable,hLaw]
  refine h.2.trans ?_
  rw [Real.coe_toNNReal _ (by positivity),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change C*((n+1:ℝ)*d*(D/W)^2)^(p+1)≤C*((1+d)*D^2)^(p+1)*((n+1:ℝ)/W^2)^(p+1)
  rw [mul_assoc C,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
  have he : (n+1:ℝ)*d*(D/W)^2=d*D^2*((n+1:ℝ)/W^2) := by ring
  rw [he]
  gcongr
  linarith

end NHBandPoisson
