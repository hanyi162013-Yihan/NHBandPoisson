module

public import NHBandPoisson.GinibreDyadicProjectionEnvelope
public import NHBandPoisson.GaussianFiniteProjectionMaximum
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Dyadic projection maxima contribute a summable scale profile.
The mean normalized disjoint-interval supremum is at most
a fixed constant times the interval count and the square root of
length times the covariance bound. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace NNReal

namespace NHBandPoisson

private theorem sqrt_two_pow (b : ℕ) : Real.sqrt ((2:ℝ)^b)=(Real.sqrt 2)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ (2:ℝ),Real.sqrt_mul (by positivity),ih,pow_succ]

theorem exists_sum_sqrt_dyadicScale_le :
    ∃ C > (0:ℝ), ∀ d : ℕ,
      (∑ b∈Finset.range (d+1), Real.sqrt ((2:ℝ)^b)*((d-b:ℕ)+1:ℝ))≤
        C*Real.sqrt ((2:ℝ)^d) := by
  let ρ := (Real.sqrt 2)⁻¹
  have hρ : 0<ρ := by unfold ρ; positivity
  have hρ' : ‖ρ‖<1 := by
    rw [Real.norm_of_nonneg hρ.le]
    apply inv_lt_one_of_one_lt₀
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let f (s : ℕ) := ((s:ℝ)+1)*ρ^s
  have hf : Summable f := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hρ').summable.add
      (summable_geometric_of_norm_lt_one hρ')
    simpa only [f,add_mul,one_mul,Pi.add_apply] using h
  have hf₀ (s : ℕ) : 0≤f s := by unfold f; positivity
  let C := 1+∑' s, f s
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hf₀)
  refine ⟨C,hC,?_⟩
  intro d
  let g (b : ℕ) := Real.sqrt ((2:ℝ)^b)*((d-b:ℕ)+1:ℝ)
  change (∑ b∈Finset.range (d+1), g b)≤_
  rw [← Finset.sum_range_reflect g (d+1)]
  calc
    _ = ∑ s∈Finset.range (d+1), Real.sqrt ((2:ℝ)^d)*f s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsd : s≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
      have h₁ : d+1-1-s=d-s := by omega
      have h₂ : d-(d-s)=s := by omega
      rw [h₁]
      unfold g f
      rw [h₂,sqrt_two_pow,sqrt_two_pow]
      have he : (Real.sqrt 2)^d=(Real.sqrt 2)^(d-s)*(Real.sqrt 2)^s := by
        rw [← pow_add,Nat.sub_add_cancel hsd]
      rw [he]
      unfold ρ
      rw [inv_pow]
      have h₃ : ((Real.sqrt 2)^s)⁻¹*(Real.sqrt 2)^s=1 :=
        inv_mul_cancel₀ (pow_ne_zero _ (by positivity))
      calc
        _ = (Real.sqrt 2)^(d-s)*((s:ℝ)+1)*1 := by ring
        _ = _ := by rw [← h₃]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum,mul_comm C]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (hf.sum_le_tsum _ (fun s _ ↦ hf₀ s)).trans (le_add_of_nonneg_left zero_le_one)

theorem exists_integral_ginibreDisjointCutIntervalSupport_le
    {U V : Type*} [Fintype U] [DecidableEq U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C > (0:ℝ), ∀ {L : ℕ}, 0<L → ∀ {v : ℝ≥0}, 0<v →
      ∀ {S : Matrix (Fin L × U) (Fin L × U) ℝ}, S.PosSemidef →
        ((v:ℝ) • 1-S).PosSemidef →
      ∀ (B : Fin L → V →L[ℝ] EuclideanSpace ℝ U) (j : ℕ),
      let μ := multivariateGaussian (0:EuclideanSpace ℝ (Fin L × U)) S
      let F := ginibreLinearSupport (ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j)
      Integrable F μ ∧ (∫ x, F x ∂μ)≤C*j*Real.sqrt ((L:ℝ)*v) := by
  obtain ⟨G,hG,hSeries⟩ := exists_sum_sqrt_dyadicScale_le
  let m := Module.finrank ℝ V+1
  let K := Real.sqrt (m:ℝ)*(1+Real.log (2*(m:ℝ))+Real.log 2)
  have hm : 0<m := by unfold m; omega
  have hK : 0<K := by
    unfold K
    have h₁ : 1≤2*(m:ℝ) := by
      have h : 1≤(m:ℝ) := by exact_mod_cast hm
      linarith
    positivity [Real.log_nonneg h₁,Real.log_nonneg (show (1:ℝ)≤2 by norm_num)]
  refine ⟨2*Real.sqrt 2*K*G,by positivity,?_⟩
  intro L hL v hv S hS hCov B j μ F
  let d := Nat.clog 2 L
  let r := Real.sqrt (v:ℝ)
  let t := r⁻¹
  let E := EuclideanSpace ℝ (Fin L × U)
  let M (b : ℕ) := ginibreDyadicProjectionMaximum B d b
  let H := ginibreDyadicProjectionEnvelope B d
  have hL' : L≤2^d := Nat.le_pow_clog (by decide) _
  have hr : 0<r := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have ht : 0<t := inv_pos.mpr hr
  have hMax (b : ℕ) : Integrable (M b) μ ∧
      (∫ x, M b x ∂μ)≤K*r*((d-b:ℕ)+1:ℝ) := by
    let R (i : ℕ) := LinearMap.range (ginibreIntervalSketch B (ginibreFinDyadicBlock L b i))
    have hDim (i : ℕ) (_ : i∈Finset.range (2^(d-b))) : Module.finrank ℝ (R i)≤m :=
      (finrank_ginibreIntervalSketch_range_le B _).trans (Nat.le_succ _)
    obtain ⟨hI,hMean⟩ := integral_gaussian_max_projectionNorm_le hS hCov
      (Finset.range (2^(d-b))) (ginibreDyadicLevel_nonempty d b) R hm hDim ht
    refine ⟨hI,hMean.trans ?_⟩
    rw [Finset.card_range,Nat.cast_pow,Nat.cast_ofNat]
    have hLog : Real.log (2*(2:ℝ)^(d-b)*m)=Real.log (2*(m:ℝ))+((d-b:ℕ):ℝ)*Real.log 2 := by
      rw [show 2*(2:ℝ)^(d-b)*m=(2*(m:ℝ))*(2:ℝ)^(d-b) by ring,
        Real.log_mul (by positivity) (by positivity),Real.log_pow]
    rw [hLog,show _/t=(Real.log (2*(m:ℝ))+((d-b:ℕ):ℝ)*Real.log 2)*r by unfold t; rw [div_inv_eq_mul]]
    have hVR : (v:ℝ)*t/2=r/2 := by
      unfold t
      rw [← show r^2=(v:ℝ) from Real.sq_sqrt v.coe_nonneg,pow_two,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
    rw [hVR]
    unfold K
    let a := Real.log (2*(m:ℝ))
    let c := Real.log 2
    have ha : 0≤a := by
      unfold a
      have he : 1≤(m:ℝ) := by exact_mod_cast hm
      exact Real.log_nonneg (by linarith)
    have hc : 0≤c := Real.log_nonneg (by norm_num)
    let N := ((d-b:ℕ):ℝ)
    have hN : 0≤N := Nat.cast_nonneg _
    change Real.sqrt (m:ℝ)*((a+N*c)*r+r/2) ≤
      Real.sqrt (m:ℝ)*(1+a+c)*r*(N+1)
    rw [mul_assoc (Real.sqrt _) (1+a+c),mul_assoc (Real.sqrt _) ((1+a+c)*r)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply (show ((a+N*c)*r+r/2)=(a+N*c+1/2)*r by ring).le.trans
    rw [mul_assoc, mul_comm r (N+1),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hr.le
    nlinarith only [ha,hc,hN,mul_nonneg hN ha]
  have hHi : Integrable H μ :=
    integrable_finsetSum _ (fun b _ ↦ (hMax b).1.const_mul _)
  have hH₀ (x : E) : 0≤H x := ginibreDyadicProjectionEnvelope_nonneg B d x
  have hF (x : E) : F x≤j*H x := ginibreLinearSupport_cutIntervals_le_envelope B j x hL'
  have hF₀ (x : E) : 0≤F x := by
    have hz : (0:E)∈ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j := by
      refine ⟨∅,fun _ ↦ 0,by simp,by simp,by simp,by simp⟩
    have hR (a : E) (ha : a∈ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j) :
        ‖a‖≤Real.sqrt (Fintype.card (Fin L):ℝ) :=
      norm_le_of_mem_ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j ha
    have h := le_csSup (bddAbove_ginibreLinearSupport_values hR x) (Set.mem_image_of_mem _ hz)
    change 0≤ginibreLinearSupport (ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j) x
    unfold ginibreLinearSupport
    simpa only [inner_zero_right] using h
  have hFm : Measurable F := (lipschitzWith_ginibreDisjointIntervalSupport B (ginibreCutIntervals L) j).continuous.measurable
  have hFi : Integrable F μ := (hHi.const_mul j).mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hF₀ x)]; exact hF x)
  refine ⟨hFi,(integral_mono hFi (hHi.const_mul _) hF).trans ?_⟩
  rw [integral_const_mul]
  have hMean : (∫ x, H x ∂μ)≤2*K*r*(G*Real.sqrt ((2:ℝ)^d)) := by
    unfold H ginibreDyadicProjectionEnvelope
    have hI (b : ℕ) (_ : b∈Finset.range (d+1)) :
        Integrable (fun x : E ↦ 2*Real.sqrt ((2:ℝ)^b)*ginibreDyadicProjectionMaximum B d b x) μ :=
      (hMax b).1.const_mul _
    rw [integral_finsetSum _ hI]
    simp_rw [integral_const_mul]
    refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hMax b).2 (by positivity)).trans ?_
    simp_rw [show ∀ b : ℕ,
      2*Real.sqrt ((2:ℝ)^b)*(K*r*((d-b:ℕ)+1:ℝ)) =
      (2*K*r)*(Real.sqrt ((2:ℝ)^b)*((d-b:ℕ)+1:ℝ)) from fun _ ↦ by ring]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hSeries d) (by positivity)
  have hPow : (2:ℝ)^d≤2*(L:ℝ) := by exact_mod_cast pow_two_clog_le_double hL
  have hPad : 2*K*r*(G*Real.sqrt ((2:ℝ)^d))≤2*K*r*(G*Real.sqrt (2*(L:ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPow) hG.le) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hMean.trans hPad) (Nat.cast_nonneg j)).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (Nat.cast_nonneg L)]
  unfold r
  ring

end NHBandPoisson
