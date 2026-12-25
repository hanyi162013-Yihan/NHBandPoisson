module

public import NHBandPoisson.CrossoverRetainedWickUnitaryEndpoint
public import NHBandPoisson.CrossoverGaussianUnitaryTail
public import NHBandPoisson.CompactReadoutL1

/-! The finite-range retained Wick score factorizes against a test
of the entire Gaussian walk, including its final incomplete block. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)

set_option maxHeartbeats 14000000 in
theorem tendsto_integral_crossoverRetainedWickUnitaryFullEndpoint_sub_zero
    [Nonempty (Fin k)] {K : Type*} {kept gap : ℕ} (hd : 0<kept+gap)
    (B : Finset K) (a : K→Fin 3→ℕ) (b : K→Fin 3→I) (c : K→ℝ)
    (ha : ∀ j∈B,∀ r,a j r≤gap)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℝ) (g : C(G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites (L n) kept gap)
    let U n (x : Fin (L n)×I→ℝ) := crossoverGaussianUnitaryPrefix (t n) x le_rfl
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W U s
  let : PseudoMetricSpace G := PseudoMetricSpace.induced
    (fun u : G ↦ (u.val : Matrix (Fin k) (Fin k) ℂ))
    Matrix.instL2OpNormedAddCommGroup.toPseudoMetricSpace
  let d := kept+gap
  let N n := (L n/d)*d
  have hN (n : ℕ) : N n≤L n := Nat.div_mul_le_self _ _
  let V n (x : Fin (L n)×I→ℝ) := crossoverGaussianUnitaryPrefix (t n) x (hN n)
  have hUc (n : ℕ) : Continuous (U n) := continuous_crossoverGaussianUnitaryPrefix _ le_rfl
  have hVc (n : ℕ) : Continuous (V n) := continuous_crossoverGaussianUnitaryPrefix _ (hN n)
  have hU (n : ℕ) : Measurable (U n) := (hUc n).measurable
  have hV (n : ℕ) : Measurable (V n) := (hVc n).measurable
  have hs (n : ℕ) : Measurable (s n) := by
    have hW : Measurable (W n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hW.const_mul ξ)))
  have hS (n : ℕ) (x : Fin (L n)×I→ℝ) : ‖s n x‖≤1 := (Complex.norm_exp_I_mul_ofReal _).le
  have hIo (n : ℕ) (x : Fin (L n)×I→ℝ) : dist (U n x) (V n x)=‖(U n x).val-(V n x).val‖ := by
    change dist (U n x).val (V n x).val=_
    rw [dist_eq_norm]
  have hI (n : ℕ) : Integrable (fun x ↦ dist (U n x) (V n x)) (ν n) := by
    refine (integrable_const (2:ℝ)).mono' ((hUc n).dist (hVc n)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg,hIo]
    exact (norm_sub_le _ _).trans_eq (by
      rw [CStarRing.norm_coe_unitary,CStarRing.norm_coe_unitary]
      norm_num)
  let M := (Fintype.card I:ℝ)*(∫ z : ℝ,|z| ∂gaussianReal 0 1)
  have hM : 0≤M := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hUpper : Tendsto (fun n ↦ (d*M)*Real.sqrt (t n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using ht₀.sqrt.const_mul (d*M)
  have hD : Tendsto (fun n ↦ ∫ x,dist (U n x) (V n x) ∂ν n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun _ ↦ integral_nonneg fun _ ↦ dist_nonneg)) (Eventually.of_forall fun n ↦ ?_)
    have hRem : L n-N n≤d := by
      have hm : L n%d+N n=L n := by dsimp only [N]; simpa only [Nat.mul_comm] using Nat.mod_add_div (L n) d
      have hl : L n%d<d := Nat.mod_lt _ hd
      omega
    have hh := integral_norm_crossoverGaussianUnitaryPrefix_sub_le (k:=k) (ht n) (hN n)
    simp_rw [hIo]
    refine hh.trans ?_
    calc
      _ = ((L n-N n:ℕ):ℝ)*M*Real.sqrt (t n) := by unfold M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hRem) hM) (Real.sqrt_nonneg _)
  have hG := tendsto_integral_norm_compactReadout_sub_zero ν U V hU hV hI hD g
  let A n := compactCharacteristicCovarianceCLM (ν n) (hU n) (hs n) (hS n) g
  let Z n := compactCharacteristicCovarianceCLM (ν n) (hV n) (hs n) (hS n) g
  have hSub : Tendsto (fun n ↦ A n-Z n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hBound : Tendsto (fun n ↦ 2*(∫ x,‖g (U n x)-g (V n x)‖ ∂ν n)) atTop (𝓝 0) :=
      by simpa only [mul_zero] using hG.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ norm_compactCharacteristicCovarianceCLM_sub_le_integral
        (ν n) (hU n) (hV n) (hs n) (hS n) g)
  have hZ : Tendsto Z atTop (𝓝 0) :=
    tendsto_integral_crossoverRetainedWickUnitaryEndpoint_sub_zero hd B a b c ha L hL t ht ht₀ T hT ξ g
  change Tendsto A atTop (𝓝 0)
  simpa only [sub_add_cancel,zero_add] using hSub.add hZ

end NHBandPoisson
