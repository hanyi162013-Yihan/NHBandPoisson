module

public import NHBandPoisson.CrossoverGaussianUnitaryCompleteBlocks

/-! The retained finite-range cyclic Wick score factorizes against
tests of the corresponding complete unitary prefixes. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)

private theorem integral_comp_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X→Y} (he : MeasurePreserving e μ ν)
    {f : Y→ℂ} (hf : Measurable f) :
    (∫ x,f (e x) ∂μ)=∫ y,f y ∂ν := by
  rw [← he.map_eq,integral_map he.aemeasurable hf.aestronglyMeasurable]

set_option maxHeartbeats 14000000 in
theorem tendsto_integral_crossoverRetainedWickUnitaryEndpoint_sub_zero
    [Nonempty (Fin k)] {K : Type*} {kept gap : ℕ} (hd : 0<kept+gap)
    (B : Finset K) (a : K→Fin 3→ℕ) (b : K→Fin 3→I) (c : K→ℝ)
    (ha : ∀ j∈B,∀ r,a j r≤gap)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (T : ℝ) (hT : ∀ᶠ n in atTop,(L n:ℝ)*t n≤T)
    (ξ : ℝ) (g : C(G,ℂ)) :
    let d := kept+gap
    let ν n := Measure.pi (fun _ : Fin (L n)×I ↦ gaussianReal 0 1)
    let W n := crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites (L n) kept gap)
    let U n (x : Fin (L n)×I→ℝ) := ginibreOrderedFinProduct
      (fun i : Fin ((L n/d)*d) ↦ crossoverGaussianUnitaryStep (t n) x (Fin.castLE (Nat.div_mul_le_self _ _) i))
    let s n (x : Fin (L n)×I→ℝ) := Complex.exp (Complex.I*(↑(ξ*W n x):ℂ))
    Tendsto (fun n ↦ (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n))
      atTop (𝓝 0) := by
  intro d ν W U s
  let N n := L n/d
  let α n := ξ*(Real.sqrt (L n:ℝ))⁻¹
  let S := (Finset.univ : Finset (Fin kept)) ×ˢ B
  let u (p : Fin kept×K) (r : Fin 3) : Fin d×I := (crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 r),b p.2 r)
  let w := crossoverWickBlockPolynomial S u (fun p ↦ c p.2)
  let X n := crossoverGaussianChannelBlockArray I d 0 (N n)
  let Y n := crossoverFiniteChannelInnovations I (L n)
  let μ := crossoverInfiniteInnovationLaw
  let π n := Measure.pi (fun _ : Fin (N n) ↦ Measure.pi (fun _ : Fin d×I ↦ gaussianReal 0 1))
  let V n (x : Fin (N n)→Fin d×I→ℝ) :=
    ginibreOrderedFinProduct (fun i ↦ crossoverGaussianUnitaryBlock (t n) (x i))
  let m n (x : Fin (N n)→Fin d×I→ℝ) := α n*∑ i,w (x i)
  let z n (x : Fin (N n)→Fin d×I→ℝ) := Complex.exp (Complex.I*(m n x:ℂ))
  have hα : Tendsto α atTop (𝓝 0) := by
    have hL' : Tendsto (fun n ↦ (L n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hL')).const_mul ξ
    simpa only [α,Function.comp_def,mul_zero] using h
  have hN (n : ℕ) : (N n:ℝ)≤L n := by exact_mod_cast Nat.div_le_self (L n) d
  have hNT : ∀ᶠ n in atTop,(N n:ℝ)*t n≤T := by
    filter_upwards [hT] with n hn
    exact (mul_le_mul_of_nonneg_right (hN n) (ht n).le).trans hn
  have hP : ∀ᶠ n in atTop,(N n:ℝ)*(α n)^2≤ξ^2 := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have hl : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n from hn)
    calc
      _ ≤ (L n:ℝ)*(α n)^2 := mul_le_mul_of_nonneg_right (hN n) (sq_nonneg _)
      _ = _ := by dsimp only [α]; rw [mul_pow,inv_pow,Real.sq_sqrt hl.le]; field_simp
  have hMain := tendsto_integral_crossoverCompactWickUnitaryProducts_tests_sub_zero
    S u (fun p ↦ c p.2) N t α ht ht₀ hα T (ξ^2) hNT hP g
  have hX (n : ℕ) : MeasurePreserving (X n) μ (π n) :=
    measurePreserving_crossoverGaussianChannelBlockArray I hd 0 (N n)
  have hY (n : ℕ) : MeasurePreserving (Y n) μ (ν n) :=
    measurePreserving_crossoverFiniteChannelInnovations I (L n)
  have hE (n : ℕ) (x : ℕ→ℝ) : z n (X n x)=s n (Y n x) := by
    have h := crossoverRetainedChannelWickSum_eq_channelBlockArray (L:=L n) (kept:=kept) (gap:=gap) B a b c ha x
    change Complex.exp (Complex.I*(↑(α n*∑ i,w (X n x i)):ℂ)) =
      Complex.exp (Complex.I*(↑(ξ*((Real.sqrt (L n:ℝ))⁻¹*∑ i∈crossoverRetainedWickSites (L n) kept gap,
        ∑ j∈B,c j*crossoverChannelWickTriple (a j) (b j) i (Y n x))):ℂ))
    rw [h]
    change Complex.exp (Complex.I*(↑(α n*∑ i,w (X n x i)):ℂ)) =
      Complex.exp (Complex.I*(↑(ξ*((Real.sqrt (L n:ℝ))⁻¹*∑ i,w (X n x i))):ℂ))
    rw [← mul_assoc]
  have hEq (n : ℕ) (x : ℕ→ℝ) : V n (X n x)=U n (Y n x) :=
    crossoverGaussianUnitaryCompleteBlocks_eq_prefix (Nat.div_mul_le_self (L n) d) (t n) x
  have hV (n : ℕ) : Measurable (V n) :=
    (continuous_ginibreOrderedFinProduct (N n)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (continuous_crossoverGaussianUnitaryBlock (t n)).measurable.comp
        (measurable_pi_apply i))
  have hU (n : ℕ) : Measurable (U n) := by
    refine (measurable_ginibreOrderedFinProduct _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    exact (continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates (t n))).measurable.comp
      (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Fin.castLE (Nat.div_mul_le_self (L n) d) i,p))
  have hz (n : ℕ) : Measurable (z n) := by
    have hw : Measurable w := measurable_crossoverWickBlockPolynomial _ _ _
    have hm : Measurable (m n) :=
      (Finset.measurable_fun_sum _ (fun i _ ↦ hw.comp (measurable_pi_apply i))).const_mul _
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm))
  have hs (n : ℕ) : Measurable (s n) := by
    have hW : Measurable (W n) := measurable_crossoverNormalizedChannelWickSumOn _ _ _ _ _
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hW.const_mul ξ)))
  refine hMain.congr fun n ↦ ?_
  change (∫ x,z n x*g (V n x) ∂π n)-(∫ x,z n x ∂π n)*(∫ x,g (V n x) ∂π n) =
    (∫ x,s n x*g (U n x) ∂ν n)-(∫ x,s n x ∂ν n)*(∫ x,g (U n x) ∂ν n)
  have hgV : Measurable (fun x ↦ g (V n x)) := g.continuous.measurable.comp (hV n)
  have hgU : Measurable (fun x ↦ g (U n x)) := g.continuous.measurable.comp (hU n)
  have hzV : Measurable (fun x ↦ z n x*g (V n x)) := (hz n).mul hgV
  have hsU : Measurable (fun x ↦ s n x*g (U n x)) := (hs n).mul hgU
  rw [← integral_comp_of_measurable (hX n) hzV,
    ← integral_comp_of_measurable (hX n) (hz n),← integral_comp_of_measurable (hX n) hgV,
    ← integral_comp_of_measurable (hY n) hsU,
    ← integral_comp_of_measurable (hY n) (hs n),← integral_comp_of_measurable (hY n) hgU]
  simp only [hE,hEq]

end NHBandPoisson
