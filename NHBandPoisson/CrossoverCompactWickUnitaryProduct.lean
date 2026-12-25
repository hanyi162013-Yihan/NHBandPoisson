module

public import NHBandPoisson.CrossoverCompactWickUnitaryBlock
public import NHBandPoisson.CrossoverMarkedBlockProductLimit

/-! On independent fixed Gaussian blocks, the joint characteristic
mark and unitary product factorize in the limit. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k d : ℕ}
local notation "I" => Fin d×(Fin k×Fin k)

set_option maxHeartbeats 9500000 in
theorem tendsto_norm_integral_crossoverCompactWickUnitaryRepresentationProducts_sub_zero
    [Nonempty (Fin k)] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ : ComplexUnitary (Fin k)→*ComplexUnitary J) (hρ : CrossoverUnitaryTaylorBound ρ)
    {K : Type*} (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ)
    (N : ℕ→ℕ) (t α : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hα₀ : Tendsto α atTop (𝓝 0))
    (T P : ℝ) (hT : ∀ᶠ n in atTop,(N n:ℝ)*t n≤T) (hP : ∀ᶠ n in atTop,(N n:ℝ)*(α n)^2≤P) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let μN n := Measure.pi (fun _ : Fin (N n) ↦ μ)
    let w := crossoverWickBlockPolynomial B u c
    let m n (x : Fin (N n)→I→ℝ) := α n*∑ i,w (x i)
    let V n (x : Fin (N n)→I→ℝ) :=
      (ρ (ginibreOrderedFinProduct (fun i ↦ crossoverGaussianUnitaryBlock (t n) (x i)))).val
    let s n (x : Fin (N n)→I→ℝ) := Complex.exp (Complex.I*(m n x:ℂ))
    Tendsto (fun n ↦
      ‖(∫ x,s n x • V n x ∂μN n)-(∫ x,s n x ∂μN n) • (∫ x,V n x ∂μN n)‖)
        atTop (𝓝 0) := by
  intro μ μN w m V s
  let f (n : ℕ) (_ : Fin (N n)) (x : I→ℝ) : Matrix J J ℂ := (ρ (crossoverGaussianUnitaryBlock (t n) x)).val
  let g (n : ℕ) (_ : Fin (N n)) (x : I→ℝ) : ℂ := Complex.exp (Complex.I*(↑(α n*w x):ℂ))
  have hρc : Continuous ρ := hρ.1
  have hF (n : ℕ) (i : Fin (N n)) (x : I→ℝ) : ‖f n i x‖≤1 :=
    (CStarRing.norm_coe_unitary (ρ (crossoverGaussianUnitaryBlock (t n) x))).le
  have hG (n : ℕ) (i : Fin (N n)) (x : I→ℝ) : ‖g n i x‖≤1 :=
    (Complex.norm_exp_I_mul_ofReal _).le
  have hf (n : ℕ) (i : Fin (N n)) : Integrable (f n i) μ :=
    (integrable_const (1:ℝ)).mono' ((continuous_subtype_val.comp
      (hρc.comp (continuous_crossoverGaussianUnitaryBlock (t n)))).aestronglyMeasurable) (ae_of_all _ (hF n i))
  have hW : Measurable w := measurable_crossoverWickBlockPolynomial B u c
  have hg (n : ℕ) (i : Fin (N n)) : Integrable (g n i) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ (hG n i))
    exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (hW.const_mul _)))).aestronglyMeasurable
  obtain ⟨R,hR,hBlock⟩ := exists_norm_integral_crossoverCompactWickUnitaryRepresentationBlock_covariance_le ρ hρ B u c
  have hCov : ∀ᶠ n in atTop,∀ i : Fin (N n),
      ‖(∫ x,g n i x • f n i x ∂μ)-(∫ x,g n i x ∂μ) • (∫ x,f n i x ∂μ)‖ ≤
        R*(|α n| * t n+(α n)^2*Real.sqrt (t n)) := by
    filter_upwards [ht₀.eventually_le_const zero_lt_one] with n hn
    exact fun _ ↦ hBlock (ht n) hn
  have hMain := tendsto_norm_integral_orderedAlgebraProduct_characteristic_sub_zero
    N (fun _ _ ↦ μ) f g hf hg hF hG (norm_one.le) t α ht₀ hα₀ T P R hR.le hT hP hCov
  have hMarked (n : ℕ) (x : Fin (N n)→I→ℝ) : s n x=∏ i,g n i (x i) := by
    unfold s m g
    rw [Finset.mul_sum,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  have hV (n : ℕ) (x : Fin (N n)→I→ℝ) : V n x=orderedAlgebraProduct (fun i ↦ f n i (x i)) := by
    let P : ComplexUnitary (Fin k)→*Matrix J J ℂ := (ComplexUnitary J).subtype.comp ρ
    change P (ginibreOrderedFinProduct _) = _
    rw [ginibreOrderedFinProduct,MonoidHom.map_list_prod,List.map_ofFn]
    rfl
  have hMarkInt (n : ℕ) : (∫ x,s n x ∂μN n)=∏ i,∫ x,g n i x ∂μ := by
    simp_rw [hMarked]
    exact integral_fintype_prod_eq_prod (g n)
  simp_rw [hMarkInt,hMarked,hV]
  exact hMain

end NHBandPoisson
