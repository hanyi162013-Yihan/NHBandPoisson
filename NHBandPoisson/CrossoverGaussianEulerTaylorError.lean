module

public import NHBandPoisson.CrossoverGaussianEulerJet

/-! A cubic Taylor remainder gives an order-three error for a
Gaussian Euler step of size epsilon squared. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

omit [DecidableEq I] in
theorem continuous_crossoverGaussianQuadraticJet (c : ℝ) (a : E) (Q : Matrix I I ℝ) :
    Continuous (crossoverGaussianQuadraticJet c a Q) := by
  unfold crossoverGaussianQuadraticJet
  have h (i : I) : Continuous (fun x : E ↦ x i) := (EuclideanSpace.proj i).continuous
  exact (continuous_const.add (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (h i))).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((h i).mul (h j))))

set_option maxHeartbeats 8900000 in
theorem abs_integral_crossoverGaussianEulerVector_sub_jet_le
    (f : E→ℝ) (hf : Continuous f) (c : ℝ) (a b : E) (Q : Matrix I I ℝ)
    {C : ℝ} (hC : 0≤C) (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet c a Q x|≤C*‖x‖^3)
    {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1) :
    let μ := multivariateGaussian (0:E) (1:Matrix I I ℝ)
    |(∫ x,f (crossoverGaussianEulerVector ε b x) ∂μ)-
      (c+ε^2*((∑ i,a i*b i)+(1/2:ℝ)*Q.trace)+(ε^4/2)*(∑ i,∑ j,Q i j*(b i*b j)))|≤
      C*ε^3*(∫ x : E,(‖x‖+‖b‖)^3 ∂μ) := by
  intro μ
  let Z := crossoverGaussianEulerVector ε b
  let J := crossoverGaussianQuadraticJet c a Q
  let g (x : E) := f (Z x)-J (Z x)
  let H (x : E) := (‖x‖+‖b‖)^3
  have hZN (x : E) : ‖Z x‖≤ε*(‖x‖+‖b‖) := by
    change ‖ε • x+ε^2 • b‖≤_
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hε,abs_of_nonneg (sq_nonneg ε)]
    rw [mul_add]
    have hε2 : ε^2≤ε := by nlinarith [mul_nonneg hε (sub_nonneg.mpr hε')]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hε2 (norm_nonneg b))
  have hB (x : E) : ‖g x‖≤(C*ε^3)*H x := by
    calc
      _ ≤ C*‖Z x‖^3 := hRem (Z x)
      _ ≤ C*(ε*(‖x‖+‖b‖))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hZN x) _) hC
      _ = _ := by rw [mul_pow]; unfold H; ring
  have hH : Integrable H μ := by
    have h₃ : MemLp (fun x : E ↦ ‖x‖+‖b‖) 3 μ :=
      ((IsGaussian.memLp_id μ 3 (by norm_num)).norm).add (memLp_const _)
    have h := h₃.integrable_norm_pow (by decide : (3:ℕ)≠0)
    exact h.congr (ae_of_all _ fun x ↦ by
      change ‖‖x‖+‖b‖‖^3=_
      rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
  have hCont : Continuous g := (hf.comp (continuous_crossoverGaussianEulerVector ε b)).sub
    ((continuous_crossoverGaussianQuadraticJet c a Q).comp (continuous_crossoverGaussianEulerVector ε b))
  have hHI := hH.const_mul (C*ε^3)
  have hg : Integrable g μ := hHI.mono' hCont.aestronglyMeasurable (ae_of_all _ hB)
  obtain ⟨hJI,hJ⟩ := integrable_and_integral_crossoverGaussianEulerVector_quadraticJet c ε a b Q
  have hFI : Integrable (fun x ↦ f (Z x)) μ := (hg.add hJI).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
  rw [← hJ,← integral_sub hFI hJI]
  change ‖∫ x,g x ∂μ‖≤_
  apply (norm_integral_le_integral_norm g).trans
  rw [← integral_const_mul]
  exact integral_mono_ae hg.norm hHI (ae_of_all _ hB)

set_option maxHeartbeats 7600000 in
theorem tendsto_crossoverGaussianEulerTest_generator
    (f : E→ℝ) (hf : Continuous f) (c : ℝ) (a b : E) (Q : Matrix I I ℝ)
    {C : ℝ} (hC : 0≤C) (hRem : ∀ x,|f x-crossoverGaussianQuadraticJet c a Q x|≤C*‖x‖^3) :
    let μ := multivariateGaussian (0:E) (1:Matrix I I ℝ)
    Tendsto (fun ε : ℝ ↦ ((∫ x,f (crossoverGaussianEulerVector ε b x) ∂μ)-c)/ε^2)
      (𝓝[>] (0:ℝ)) (𝓝 ((∑ i,a i*b i)+(1/2:ℝ)*Q.trace)) := by
  intro μ
  let B := ∫ x : E,(‖x‖+‖b‖)^3 ∂μ
  let D := ∑ i,∑ j,Q i j*(b i*b j)
  let L := (∑ i,a i*b i)+(1/2:ℝ)*Q.trace
  let u (ε : ℝ) := ∫ x,f (crossoverGaussianEulerVector ε b x) ∂μ
  let H (ε : ℝ) := C*ε*B+(ε^2/2)*|D|
  have hE : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hH : Tendsto H (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := (((hE.const_mul C).mul_const B).add ((hE.pow 2).div_const 2 |>.mul_const |D|))
    simpa only [H,id_eq,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] using h
  have hOne : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),ε<1 := hE.eventually_lt_const zero_lt_one
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),0<ε := self_mem_nhdsWithin
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hH
  filter_upwards [hOne,hPos] with ε he₁ he₀
  let d := u ε-(c+ε^2*L+(ε^4/2)*D)
  have hd : |d|≤C*ε^3*B :=
    abs_integral_crossoverGaussianEulerVector_sub_jet_le f hf c a b Q hC hRem he₀.le he₁.le
  have hEq : (u ε-c)/ε^2-L=d/ε^2+(ε^2/2)*D := by
    unfold d
    field_simp [he₀.ne']
    ring
  change dist ((u ε-c)/ε^2) L≤H ε
  rw [Real.dist_eq,hEq]
  calc
    _ ≤ |d/ε^2|+|(ε^2/2)*D| := abs_add_le _ _
    _ ≤ (C*ε^3*B)/ε^2+(ε^2/2)*|D| := by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg ε),
        abs_of_nonneg (div_nonneg (sq_nonneg ε) (by norm_num))]
      exact add_le_add (div_le_div_of_nonneg_right hd (sq_nonneg ε)) le_rfl
    _ = H ε := by
      unfold H
      field_simp [he₀.ne']

end NHBandPoisson
