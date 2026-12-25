module

public import NHBandPoisson.GinibreOrbitalKernelDeterminant
public import NHBandPoisson.GinibreOrbitalCornerSecular
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The all-order orbital formula supplies a continuous divided Ginibre density at collisions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set Topology

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin n
local notation "U" => ComplexUnitary I

def ginibreOrbitalDiagonalIntegral (z : I → ℂ) : ℂ :=
  ∫ u, ginibreOrbitalInsertion (Matrix.diagonal z) u ∂complexUnitaryHaar I

theorem continuous_ginibreOrbitalDiagonalIntegral :
    Continuous (ginibreOrbitalDiagonalIntegral (n:=n)) := by
  let f (z : I → ℂ) (u : U) := ginibreOrbitalInsertion (Matrix.diagonal z) u
  have hS (z : I → ℂ) : Continuous (f z) := by
    let D := Matrix.diagonal z
    have hu : Continuous (fun u : U ↦ u.val) := continuous_subtype_val
    have hM : Continuous (fun u : U ↦ (u.valᴴ*D*u.val-D)*Dᴴ) :=
      ((((hu.matrix_conjTranspose.mul continuous_const).mul hu).sub continuous_const).mul continuous_const)
    exact Complex.continuous_exp.comp hM.matrix_trace
  have hP (u : U) : Continuous (fun z ↦ f z u) := by
    have hD : Continuous (Matrix.diagonal : (I → ℂ) → Matrix I I ℂ) := by
      apply continuous_matrix
      intro i j
      by_cases hij : i=j
      · subst j
        simpa only [Matrix.diagonal_apply_eq] using (continuous_apply i : Continuous (fun z : I → ℂ ↦ z i))
      · simpa only [Matrix.diagonal_apply_ne _ hij] using (continuous_const : Continuous (fun _ : I → ℂ ↦ (0:ℂ)))
    have hM : Continuous (fun z ↦ (u.valᴴ*Matrix.diagonal z*u.val-Matrix.diagonal z)*(Matrix.diagonal z)ᴴ) :=
      ((((continuous_const.mul hD).mul continuous_const).sub hD).mul hD.matrix_conjTranspose)
    exact Complex.continuous_exp.comp hM.matrix_trace
  apply continuous_iff_continuousAt.mpr
  intro z
  change Tendsto (fun a ↦ ∫ u, f a u ∂complexUnitaryHaar I) (𝓝 z) (𝓝 (∫ u, f z u ∂complexUnitaryHaar I))
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun a ↦ (hS a).aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ Eventually.of_forall (norm_ginibreOrbitalInsertion_le_one _))
    (integrable_const _) (Eventually.of_forall fun u ↦ (hP u).continuousAt.tendsto)

theorem dense_injective_ginibreSpectra (n : ℕ) : Dense {z : Fin n → ℂ | Function.Injective z} := by
  intro z
  let d (i : Fin n) : ℂ := i.val
  let p (t : ℂ) (i : Fin n) := z i+t*d i
  let r (ij : Fin n × Fin n) := (z ij.2-z ij.1)/(d ij.1-d ij.2)
  have hD : Dense (Set.range r)ᶜ := Set.Countable.dense_compl ℂ (Set.finite_range r).countable
  have hP : Continuous p := continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)
  have hSub : p '' (Set.range r)ᶜ ⊆ {z : Fin n → ℂ | Function.Injective z} := by
    rintro _ ⟨t,ht,rfl⟩ i j hEq
    by_contra hij
    have hd : d i≠d j := by
      intro h
      apply hij
      apply Fin.ext
      unfold d at h
      exact_mod_cast h
    have ht' : t = r (i,j) := by
      apply (eq_div_iff (sub_ne_zero.mpr hd)).mpr
      change z i+t*d i=z j+t*d j at hEq
      change t*(d i-d j)=z j-z i
      linear_combination hEq
    exact ht ⟨(i,j),ht'.symm⟩
  have h := closure_mono hSub (mem_closure_image (f:=p) hP.continuousAt (hD (0:ℂ)))
  simpa [p] using h

def ginibreDividedFactorialDensity (z : I → ℂ) : ℝ :=
  (ginibreOrbitalDiagonalIntegral z).re/ginibreOrbitalCorrelationConstant n

theorem continuous_ginibreDividedFactorialDensity :
    Continuous (ginibreDividedFactorialDensity (n:=n)) :=
  (Complex.continuous_re.comp continuous_ginibreOrbitalDiagonalIntegral).div_const _

theorem ginibreDividedFactorialDensity_of_injective (z : I → ℂ) (hz : Function.Injective z) :
    ginibreDividedFactorialDensity z=ginibreFactorialDensity z/squaredVandermonde z := by
  unfold ginibreDividedFactorialDensity ginibreOrbitalDiagonalIntegral
  rw [integral_ginibreOrbitalInsertion_eq_dividedFactorialDensity z hz,Complex.ofReal_re,
    mul_div_cancel_left₀ _ (ginibreOrbitalCorrelationConstant_pos n).ne']

theorem ginibreDividedFactorialDensity_nonneg (z : I → ℂ) : 0≤ginibreDividedFactorialDensity z := by
  have hC : IsClosed {w : I → ℂ | 0≤ginibreDividedFactorialDensity w} :=
    isClosed_le continuous_const continuous_ginibreDividedFactorialDensity
  have hSub : {w : I → ℂ | Function.Injective w} ⊆ {w : I → ℂ | 0≤ginibreDividedFactorialDensity w} := by
    intro w hw
    change 0≤ginibreDividedFactorialDensity w
    rw [ginibreDividedFactorialDensity_of_injective w hw]
    exact div_nonneg (ginibreFactorialDensity_nonneg w) (sq_nonneg _)
  exact closure_minimal hSub hC (dense_injective_ginibreSpectra n z)

theorem ginibreOrbitalDiagonalIntegral_eq (z : I → ℂ) :
    ginibreOrbitalDiagonalIntegral z =
      ((ginibreOrbitalCorrelationConstant n*ginibreDividedFactorialDensity z:ℝ):ℂ) := by
  have hC : IsClosed {w : I → ℂ | ginibreOrbitalDiagonalIntegral w =
      ((ginibreOrbitalCorrelationConstant n*ginibreDividedFactorialDensity w:ℝ):ℂ)} :=
    isClosed_eq continuous_ginibreOrbitalDiagonalIntegral (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_ginibreDividedFactorialDensity))
  have hSub : {w : I → ℂ | Function.Injective w} ⊆ {w : I → ℂ | ginibreOrbitalDiagonalIntegral w =
      ((ginibreOrbitalCorrelationConstant n*ginibreDividedFactorialDensity w:ℝ):ℂ)} := by
    intro w hw
    change ginibreOrbitalDiagonalIntegral w=
      ((ginibreOrbitalCorrelationConstant n*ginibreDividedFactorialDensity w:ℝ):ℂ)
    rw [ginibreDividedFactorialDensity_of_injective w hw,ginibreOrbitalDiagonalIntegral]
    exact integral_ginibreOrbitalInsertion_eq_dividedFactorialDensity w hw
  exact closure_minimal hSub hC (dense_injective_ginibreSpectra n z)

theorem ginibreFactorialDensity_eq_squaredVandermonde_mul_divided (z : I → ℂ) :
    ginibreFactorialDensity z=squaredVandermonde z*ginibreDividedFactorialDensity z := by
  have h := integral_ginibreOrbitalInsertion_mul_squaredVandermonde z
  change ginibreOrbitalDiagonalIntegral z*(squaredVandermonde z:ℂ)=_ at h
  rw [ginibreOrbitalDiagonalIntegral_eq,← Complex.ofReal_mul] at h
  have he := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  change _=squaredVandermonde z*ginibreDividedFactorialDensity z
  apply mul_left_cancel₀ (ginibreOrbitalCorrelationConstant_pos n).ne'
  unfold ginibreFactorialDensity
  rw [← he]
  ring

end NHBandPoisson
