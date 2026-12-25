module

public import NHBandPoisson.CrossoverConeWeylRadialComposition
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity

/-! The symmetrized Weyl density defines a measurable analytic
transition kernel. Collisions have zero mass, and the density
composition identity lifts to exact kernel composition. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace NHBandPoisson

local notation "X[" k "]" => Fin k → ℝ
local notation "μ[" k "]" => Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))

theorem crossoverConeWeylDenominator_eq_zero_of_not_injective {k : ℕ} {x : X[k]}
    (hx : ¬Injective x) : crossoverConeWeylDenominator x = 0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hx
  rw [crossoverConeWeylDenominator_eq_vandermonde,
    Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i,j,congrArg Real.exp hij,hne⟩,mul_zero]

theorem crossoverConeWeylRadialDensity_zero_of_input_collision {k : ℕ} (T : ℝ)
    {x : X[k]} (hx : ¬Injective x) (y : X[k]) : crossoverConeWeylRadialDensity T x y = 0 := by
  unfold crossoverConeWeylRadialDensity
  rw [crossoverConeWeylDenominator_eq_zero_of_not_injective hx,mul_zero,div_zero,zero_mul]

theorem crossoverConeWeylRadialDensity_zero_of_output_collision {k : ℕ} (T : ℝ)
    (x : X[k]) {y : X[k]} (hy : ¬Injective y) : crossoverConeWeylRadialDensity T x y = 0 := by
  unfold crossoverConeWeylRadialDensity
  rw [crossoverConeWeylDenominator_eq_zero_of_not_injective hy,mul_zero,mul_zero]

theorem crossoverConeWeylRadialDensity_perm_input {k : ℕ} (T : ℝ)
    (x y : X[k]) (σ : Equiv.Perm (Fin k)) :
    crossoverConeWeylRadialDensity T (x ∘ σ) y = crossoverConeWeylRadialDensity T x y := by
  let s : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  have hA : crossoverConeGaussianAlternant T (x ∘ σ) y = s*crossoverConeGaussianAlternant T x y :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i))
  have hD : crossoverConeWeylDenominator (x ∘ σ) = s*crossoverConeWeylDenominator x :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦ Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*x j))
  have hs : s ≠ 0 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [s,h]
  unfold crossoverConeWeylRadialDensity
  rw [hA,hD]
  by_cases hx : crossoverConeWeylDenominator x = 0
  · simp [hx]
  · field_simp [hs,hx,Nat.factorial_ne_zero]

theorem crossoverConeWeylRadialDensity_perm_output {k : ℕ} (T : ℝ)
    (x y : X[k]) (σ : Equiv.Perm (Fin k)) :
    crossoverConeWeylRadialDensity T x (y ∘ σ) = crossoverConeWeylRadialDensity T x y := by
  let s : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  have hs : s*s = 1 := by
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h | h <;> simp [s,h]
  have hA : crossoverConeGaussianAlternant T x (y ∘ σ) = s*crossoverConeGaussianAlternant T x y :=
    Matrix.det_permute σ (Matrix.of fun i j : Fin k ↦ gaussianPDFReal (x j) T.toNNReal (y i))
  have hD : crossoverConeWeylDenominator (y ∘ σ) = s*crossoverConeWeylDenominator y :=
    Matrix.det_permute' σ (Matrix.of fun i j : Fin k ↦ Real.exp (((i.val:ℝ)-ginibreWeylFrequencyCenter k)*y j))
  unfold crossoverConeWeylRadialDensity
  rw [hA,hD,mul_mul_mul_comm,hs,one_mul]

private theorem ginibreOrbitalRealIntegral_pos {k : ℕ} (a b : X[k]) :
    0 < ginibreOrbitalRealIntegral a b := by
  unfold ginibreOrbitalRealIntegral ginibreOrbitalRealWeight
  apply integral_exp_pos
  exact (continuous_ginibreOrbitalRealWeight a b).integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

private theorem crossoverConeWeylRadialDensity_pos_sorted {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x y : X[k]} (hx : StrictMono x) (hy : StrictMono y) :
    0 < crossoverConeWeylRadialDensity T x y := by
  let a (i : Fin k) := x i/T
  have ha : StrictMono a := fun i j h ↦ div_lt_div_of_pos_right (hx h) hT
  have hO := ginibreOrbitalRealIntegral_pos y a
  rw [ginibreOrbitalRealIntegral_eq_det k y a hy ha] at hO
  have hV : 0 < (Matrix.vandermonde y).det * (Matrix.vandermonde a).det :=
    mul_pos (ginibreVandermonde_det_pos y hy) (ginibreVandermonde_det_pos a ha)
  have hF : 0 < ∏ j : Fin k,(j.val.factorial:ℝ) := Finset.prod_pos fun _ _ ↦ by positivity
  have hDet : 0 < (ginibreOrbitalExpMatrix y a).det :=
    (div_pos_iff_of_pos_right hV).mp (pos_of_mul_pos_right hO hF.le)
  have hG : 0 < crossoverConeGaussianOrbitalFactor T x y := by
    unfold crossoverConeGaussianOrbitalFactor
    apply mul_pos <;> apply Finset.prod_pos <;> intro i hi <;> positivity
  rw [crossoverConeWeylRadialDensity,crossoverConeGaussianAlternant_eq_orbitalDet hT]
  apply mul_pos (div_pos (Real.exp_pos _) (mul_pos (by positivity) (crossoverConeWeylDenominator_pos hx)))
  exact mul_pos (mul_pos hG hDet) (crossoverConeWeylDenominator_pos hy)

theorem crossoverConeWeylRadialDensity_pos_of_injective {k : ℕ} {T : ℝ} (hT : 0 < T)
    {x y : X[k]} (hx : Injective x) (hy : Injective y) :
    0 < crossoverConeWeylRadialDensity T x y := by
  rw [← crossoverConeWeylRadialDensity_perm_input T x y (Tuple.sort x),
    ← crossoverConeWeylRadialDensity_perm_output T (x ∘ Tuple.sort x) y (Tuple.sort y)]
  exact crossoverConeWeylRadialDensity_pos_sorted hT
    ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective))
    ((Tuple.monotone_sort y).strictMono_of_injective (hy.comp (Tuple.sort y).injective))

theorem crossoverConeWeylRadialDensity_nonneg_all {k : ℕ} {T : ℝ} (hT : 0 < T) (x y : X[k]) :
    0 ≤ crossoverConeWeylRadialDensity T x y := by
  by_cases hx : Injective x
  · rw [← crossoverConeWeylRadialDensity_perm_input T x y (Tuple.sort x)]
    exact crossoverConeWeylRadialDensity_nonneg hT
      ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)) y
  · rw [crossoverConeWeylRadialDensity_zero_of_input_collision T hx]

theorem measurable_crossoverConeWeylRadialDensity {k : ℕ} (T : ℝ) :
    Measurable (Function.uncurry (crossoverConeWeylRadialDensity (k := k) T)) := by
  let A (p : X[k] × X[k]) := crossoverConeGaussianAlternant T p.1 p.2
  let D := crossoverConeWeylDenominator (k := k)
  have hA : Measurable A := by
    have hEnt (i j : Fin k) :
        Measurable (fun p : X[k] × X[k] ↦ gaussianPDFReal (p.1 j) T.toNNReal (p.2 i)) := by
      let B (p : X[k] × X[k]) := (p.1 j,(T.toNNReal,p.2 i))
      have hB : Measurable B := (measurable_fst.eval (a := j)).prodMk
        (measurable_const.prodMk (measurable_snd.eval (a := i)))
      exact measurable_uncurry_gaussianPDFReal.comp hB
    apply (continuous_id.matrix_det.measurable).comp
    exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hEnt i j
  have hD : Measurable D := by
    unfold D crossoverConeWeylDenominator
    apply (continuous_id.matrix_det.measurable).comp
    exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      Real.measurable_exp.comp ((measurable_pi_apply j).const_mul _)
  exact (measurable_const.div ((hD.comp measurable_fst).const_mul _)).mul
    (hA.mul (hD.comp measurable_snd))

def crossoverConeWeylRadialKernel (k : ℕ) (T : ℝ) : Kernel X[k] X[k] :=
  (Kernel.const X[k] μ[k]).withDensity (fun x y ↦ ENNReal.ofReal (crossoverConeWeylRadialDensity T x y))

theorem crossoverConeWeylRadialKernel_apply {k : ℕ} (T : ℝ) (x : X[k]) :
    crossoverConeWeylRadialKernel k T x =
      μ[k].withDensity (fun y ↦ ENNReal.ofReal (crossoverConeWeylRadialDensity T x y)) := by
  unfold crossoverConeWeylRadialKernel
  rw [Kernel.withDensity_apply _ (measurable_crossoverConeWeylRadialDensity T).ennreal_ofReal,Kernel.const_apply]

theorem crossoverConeWeylRadialKernel_apply_univ {k : ℕ} {T : ℝ} (hT : 0 < T) (x : X[k]) :
    crossoverConeWeylRadialKernel k T x Set.univ = if Injective x then 1 else 0 := by
  classical
  by_cases hx : Injective x
  · rw [ite_eq_left hx,crossoverConeWeylRadialKernel_apply]
    simp_rw [← crossoverConeWeylRadialDensity_perm_input T x _ (Tuple.sort x)]
    exact measure_univ (μ := (crossoverConeWeylRadialLaw hT
      ((Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)) : Measure X[k]))
  · rw [ite_eq_right hx,crossoverConeWeylRadialKernel_apply]
    simp only [crossoverConeWeylRadialDensity_zero_of_input_collision T hx,ENNReal.ofReal_zero]
    change (μ[k].withDensity 0) Set.univ = 0
    rw [withDensity_zero]
    simp

theorem lintegral_crossoverConeWeylRadialDensity_comp {k : ℕ} {S T : ℝ}
    (hS : 0 < S) (hT : 0 < T) (x z : X[k]) :
    (∫⁻ y, ENNReal.ofReal (crossoverConeWeylRadialDensity S x y) *
      ENNReal.ofReal (crossoverConeWeylRadialDensity T y z) ∂μ[k]) =
      ENNReal.ofReal (crossoverConeWeylRadialDensity (S+T) x z) := by
  by_cases hx : Injective x
  · by_cases hz : Injective z
    · let x₀ := x ∘ Tuple.sort x
      have hx₀ : StrictMono x₀ := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
      have hComp :
          (∫ y, crossoverConeWeylRadialDensity S x y * crossoverConeWeylRadialDensity T y z ∂μ[k]) =
            crossoverConeWeylRadialDensity (S+T) x z := by
        simp_rw [← crossoverConeWeylRadialDensity_perm_input _ x _ (Tuple.sort x)]
        exact integral_crossoverConeWeylRadialDensity_comp hS hT hx₀ z
      have hI := Integrable.of_integral_ne_zero
        (hComp.trans_ne (crossoverConeWeylRadialDensity_pos_of_injective (add_pos hS hT) hx hz).ne')
      simp_rw [← ENNReal.ofReal_mul (crossoverConeWeylRadialDensity_nonneg_all hS x _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun y ↦
        mul_nonneg (crossoverConeWeylRadialDensity_nonneg_all hS x y)
          (crossoverConeWeylRadialDensity_nonneg_all hT y z)),hComp]
    · simp only [crossoverConeWeylRadialDensity_zero_of_output_collision _ _ hz,ENNReal.ofReal_zero,
        mul_zero,lintegral_zero]
  · simp only [crossoverConeWeylRadialDensity_zero_of_input_collision _ hx,ENNReal.ofReal_zero,
      zero_mul,lintegral_zero]

theorem crossoverConeWeylRadialKernel_semigroup {k : ℕ} {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    crossoverConeWeylRadialKernel k T ∘ₖ crossoverConeWeylRadialKernel k S =
      crossoverConeWeylRadialKernel k (S+T) := by
  ext x A hA
  let F (y : X[k]) := ENNReal.ofReal (crossoverConeWeylRadialDensity S x y)
  let G (y z : X[k]) := ENNReal.ofReal (crossoverConeWeylRadialDensity T y z)
  have hF : Measurable F := (measurable_crossoverConeWeylRadialDensity_right S x).ennreal_ofReal
  have hG : Measurable (Function.uncurry G) := (measurable_crossoverConeWeylRadialDensity T).ennreal_ofReal
  rw [Kernel.comp_apply' _ _ _ hA]
  simp_rw [crossoverConeWeylRadialKernel_apply,withDensity_apply _ hA]
  change (∫⁻ y, (∫⁻ z in A, G y z ∂μ[k]) ∂μ[k].withDensity F) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hF
    (hG.lintegral_prod_right (ν := μ[k].restrict A))]
  change (∫⁻ y, F y * (∫⁻ z in A, G y z ∂μ[k]) ∂μ[k]) = _
  have hTerm (y : X[k]) :
      F y * (∫⁻ z in A, G y z ∂μ[k]) = ∫⁻ z in A, F y * G y z ∂μ[k] :=
    (lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id))).symm
  simp_rw [hTerm]
  have hProd : Measurable (Function.uncurry fun y z ↦ F y*G y z) :=
    (hF.comp measurable_fst).mul hG
  rw [lintegral_lintegral_swap hProd.aemeasurable]
  simp_rw [show ∀ z, (∫⁻ y, F y*G y z ∂μ[k]) = ENNReal.ofReal (crossoverConeWeylRadialDensity (S+T) x z)
    from lintegral_crossoverConeWeylRadialDensity_comp hS hT x]

end NHBandPoisson
