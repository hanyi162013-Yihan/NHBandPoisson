module

public import NHBandPoisson.CrossoverGaussianUnitaryBlockGridReadout
public import NHBandPoisson.IndependentCompactMarkProductTests
public import NHBandPoisson.CrossoverCompactFreeHeatCubicEndpoint

/-! The retained cyclic Wick score decouples from continuous tests of
the block-aligned Gaussian unitary grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k r : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)

set_option maxHeartbeats 24000000 in
theorem tendsto_integral_crossoverRetainedWickGaussianBlockGrid_sub_zero
    [Nonempty (Fin k)] {K : Type*} {kept gap : ℕ} (hd : 0<kept+gap)
    (B : Finset K) (a : K→Fin 3→ℕ) (b : K→Fin 3→I) (c : K→ℝ)
    (ha : ∀ j∈B,∀ r,a j r≤gap)
    (v : Fin (r+1)→unitInterval) (hv : Monotone v) (hv₀ : v 0=0) (hv₁ : v (Fin.last r)=1)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℝ) (g : C(Fin (r+1)→G,ℂ)) :
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites (L n) kept gap)
    let U n := crossoverGaussianUnitaryBlockGrid (L:=L n) (kept+gap) v (t n)
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro ν W U s
  let : MetricSpace G := MetricSpace.induced (fun u : G ↦ (u.val : Matrix (Fin k) (Fin k) ℂ))
    Subtype.val_injective Matrix.instL2OpNormedAddCommGroup.toMetricSpace
  let d := kept+gap
  let α n := ξ*(Real.sqrt (L n:ℝ))⁻¹
  let S := (Finset.univ : Finset (Fin kept)) ×ˢ B
  let p (j : Fin kept×K) (i : Fin 3) : Fin d×I := (crossoverWickBlockOffset (gap:=gap) j.1 (a j.2 i),b j.2 i)
  let w := crossoverWickBlockPolynomial S p (fun j ↦ c j.2)
  let o n := crossoverBlockGridIntervalStart (L n) d v
  let N n := crossoverBlockGridIntervalLength (L n) d v
  let X n (x : ℕ→ℝ) (i : Fin r) := crossoverGaussianChannelBlockArray I d (o n i) (N n i) x
  let Y n := crossoverFiniteChannelInnovations I (L n)
  let Q n i := Measure.pi (fun _ : Fin (N n i) ↦ Measure.pi (fun _ : Fin d×I ↦ gaussianReal 0 1))
  let Z n (i : Fin r) (x : Fin (N n i)→Fin d×I→ℝ) := ginibreOrderedFinProduct
    (fun j ↦ crossoverGaussianUnitaryBlock (t n) (x j))
  let m n (i : Fin r) (x : Fin (N n i)→Fin d×I→ℝ) := α n*∑ j,w (x j)
  let z n (i : Fin r) (x : Fin (N n i)→Fin d×I→ℝ) := Complex.exp (Complex.I*(m n i x:ℂ))
  let Qπ n := Measure.pi (Q n)
  let Zπ n (x : (i : Fin r)→Fin (N n i)→Fin d×I→ℝ) := crossoverUnitaryPrefixes (fun i ↦ Z n i (x i))
  let zπ n (x : (i : Fin r)→Fin (N n i)→Fin d×I→ℝ) := ∏ i,z n i (x i)
  let g' := g.comp ⟨crossoverUnitaryPrefixes,continuous_crossoverUnitaryPrefixes⟩
  have hα : Tendsto α atTop (𝓝 0) := by
    have hL' : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL')).const_mul ξ
    simpa only [α,Function.comp_def,mul_zero] using h
  have hN (n : ℕ) (i : Fin r) : (N n i:ℝ)≤L n := by
    have hi : v i.succ≤1 := (v i.succ).property.2
    have hh := crossoverBlockGridIndex_mono (L n) d hi
    rw [crossoverBlockGridIndex_one] at hh
    have hNat : N n i≤L n := (Nat.sub_le _ _).trans (hh.trans (Nat.div_le_self _ _))
    exact_mod_cast hNat
  have hNT (i : Fin r) : ∀ᶠ n in atTop,(N n i:ℝ)*t n≤T := by
    filter_upwards [hT] with n hn
    exact (mul_le_mul_of_nonneg_right (hN n i) (ht n).le).trans hn
  have hNP (i : Fin r) : ∀ᶠ n in atTop,(N n i:ℝ)*(α n)^2≤ξ^2 := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hl : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from hn)
    calc
      _ ≤ (L n:ℝ)*(α n)^2 := mul_le_mul_of_nonneg_right (hN n i) (sq_nonneg _)
      _ = _ := by dsimp only [α]; rw [mul_pow,inv_pow,Real.sq_sqrt hl.le]; field_simp
  have hZ (n : ℕ) (i : Fin r) : Measurable (Z n i) :=
    (measurable_ginibreOrderedFinProduct _).comp (measurable_pi_iff.mpr fun j ↦
      (continuous_crossoverGaussianUnitaryBlock (t n)).measurable.comp (measurable_pi_apply j))
  have hw : Measurable w := measurable_crossoverWickBlockPolynomial _ _ _
  have hz (n : ℕ) (i : Fin r) : Measurable (z n i) := by
    have hm : Measurable (m n i) :=
      (Finset.measurable_fun_sum _ (fun j _ ↦ hw.comp (measurable_pi_apply j))).const_mul _
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm))
  have hz₁ (n : ℕ) (i : Fin r) (x : Fin (N n i)→Fin d×I→ℝ) : ‖z n i x‖≤1 :=
    (Complex.norm_exp_I_mul_ofReal _).le
  let : ∀ n i,IsProbabilityMeasure (Q n i) := fun _ _ ↦ inferInstance
  have hInd := tendsto_integral_of_independent_compactSegmentCovariances Q Z z hZ hz hz₁
    (fun i f ↦ tendsto_integral_crossoverCompactWickUnitaryProducts_tests_sub_zero
      S p (fun j ↦ c j.2) (fun n ↦ N n i) t α ht ht₀ hα T (ξ^2) (hNT i) (hNP i) f) g'
  have hX (n : ℕ) : MeasurePreserving (X n) crossoverInfiniteInnovationLaw (Qπ n) :=
    measurePreserving_crossoverGaussianChannelBlockArrays hd (o n) (N n)
      (injective_crossoverBlockGridIntervals (L n) d v hv)
  have hY (n : ℕ) : MeasurePreserving (Y n) crossoverInfiniteInnovationLaw (ν n) :=
    measurePreserving_crossoverFiniteChannelInnovations I (L n)
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverGaussianUnitaryBlockGrid _ _ _
  have hs (n : ℕ) : Measurable (s n) := by
    have hW : Measurable (W n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hW.const_mul ξ)))
  have hZπ (n : ℕ) : Measurable (Zπ n) := continuous_crossoverUnitaryPrefixes.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (hZ n i).comp (measurable_pi_apply i))
  have hzπ (n : ℕ) : Measurable (zπ n) := Finset.measurable_fun_prod _ fun i _ ↦ (hz n i).comp (measurable_pi_apply i)
  have hUE (n : ℕ) (x : ℕ→ℝ) : Zπ n (X n x)=U n (Y n x) :=
    (crossoverGaussianUnitaryBlockGrid_eq_intervals (L:=L n) d v hv hv₀ (t n) x).symm
  have hsE (n : ℕ) (x : ℕ→ℝ) : zπ n (X n x)=s n (Y n x) := by
    let w₀ j := w (crossoverGaussianChannelBlock I d x j)
    have hSum :
        (∑ i : Fin r,∑ j : Fin (N n i),w (X n x i j)) =
          ∑ j : Fin (L n/d),w (crossoverGaussianChannelBlockArray I d 0 (L n/d) x j) := by
      have he (i : Fin r) : (∑ j : Fin (N n i),w (X n x i j)) =
          ∑ j∈Finset.range (N n i),w₀ (o n i+j) := by
        change (∑ j : Fin (N n i),w₀ (o n i+j.val)) = _
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ w₀ (o n i+j)) (N n i)
      simp only [he]
      calc
        _ = ∑ j∈Finset.range (L n/d),w₀ j := sum_crossoverBlockGridIntervals (L n) d v hv hv₀ hv₁ w₀
        _ = _ := by
          simp only [crossoverGaussianChannelBlockArray,zero_add]
          exact (Fin.sum_univ_eq_sum_range w₀ _).symm
    have hKeep := crossoverRetainedChannelWickSum_eq_channelBlockArray (L:=L n) (kept:=kept) (gap:=gap) B a b c ha x
    change (∏ i : Fin r,Complex.exp (Complex.I*(↑(α n*∑ j,w (X n x i j)):ℂ))) =
      Complex.exp (Complex.I*(↑(ξ*W n (Y n x)):ℂ))
    rw [← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_sum,← Finset.mul_sum,hSum]
    change Complex.exp (Complex.I*(↑(α n*∑ j,w (crossoverGaussianChannelBlockArray I d 0 (L n/d) x j)):ℂ))=
      Complex.exp (Complex.I*(↑(ξ*((Real.sqrt (L n:ℝ))⁻¹*∑ i∈crossoverRetainedWickSites (L n) kept gap,
        ∑ j∈B,c j*crossoverChannelWickTriple (a j) (b j) i (Y n x))):ℂ))
    change (∑ i∈crossoverRetainedWickSites (L n) kept gap,
      ∑ j∈B,c j*crossoverChannelWickTriple (a j) (b j) i (Y n x)) =
        ∑ j,w (crossoverGaussianChannelBlockArray I d 0 (L n/d) x j) at hKeep
    rw [hKeep]
    simp only [α,mul_assoc]
  refine hInd.congr fun n ↦ ?_
  change (∫ x,zπ n x*g (Zπ n x) ∂Qπ n)-(∫ x,zπ n x ∂Qπ n)*(∫ x,g (Zπ n x) ∂Qπ n) =
    (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n)
  rw [← compact_covariance_pullback (hX n) (hZπ n) (hzπ n) g,
    ← compact_covariance_pullback (hY n) (hU n) (hs n) g]
  simp only [hsE,hUE]

end NHBandPoisson
