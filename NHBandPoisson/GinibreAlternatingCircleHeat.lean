module

public import NHBandPoisson.GinibreAlternatingKernelComposition
public import NHBandPoisson.GinibreCircleHeatBounds

/-! The alternating determinant of the one-angle kernels has exact
composition on the torus. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {T : ℝ} [Fact (0<T)]

local notation "A" => AddCircle T
local notation "ν" => (AddCircle.haarAddCircle : Measure A)

def ginibreCircleHeatEntry (t : ℝ≥0) (x y : A) : ℂ :=
  (ginibreCircleHeatKernel T t (y-x)).toReal

private theorem ginibreCircleHeatEntry_pair (s t : ℝ≥0) (hs : 0<s) (ht : 0<t)
    (x z : A) :
    Integrable (fun y ↦ ginibreCircleHeatEntry s x y*ginibreCircleHeatEntry t y z) ν ∧
    (∫ y, ginibreCircleHeatEntry s x y*ginibreCircleHeatEntry t y z ∂ν) =
      ginibreCircleHeatEntry (s+t) x z := by
  let f (a : A) := ginibreCircleHeatKernel T s a*ginibreCircleHeatKernel T t ((z-x)-a)
  let g (y : A) := ginibreCircleHeatKernel T s (y-x)*ginibreCircleHeatKernel T t (z-y)
  have hg : Measurable g := ((measurable_ginibreCircleHeatKernel s).comp
    (measurable_id.sub measurable_const)).mul ((measurable_ginibreCircleHeatKernel t).comp
      (measurable_const.sub measurable_id))
  have hT (y : A) : g y < ⊤ := ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ginibreCircleHeatKernel_ne_top s hs _))
    (lt_top_iff_ne_top.mpr (ginibreCircleHeatKernel_ne_top t ht _))
  have hEq (a : A) : g (a+x)=f a := by
    unfold g f
    rw [add_sub_cancel_right,show z-(a+x)=z-x-a by abel]
  have hInt : (∫⁻ y, g y ∂ν) = ginibreCircleHeatKernel T (s+t) (z-x) := by
    rw [← lintegral_add_right_eq_self (μ := ν) (f := g) x]
    simp_rw [hEq]
    exact lintegral_ginibreCircleHeatKernel_convolution s t hs ht _
  have hG : Integrable (fun y ↦ (g y).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable
      (hInt ▸ ginibreCircleHeatKernel_ne_top (s+t) (by positivity) (z-x))
  have hFG (y : A) : ginibreCircleHeatEntry s x y*ginibreCircleHeatEntry t y z =
      ((g y).toReal:ℂ) := by
    unfold ginibreCircleHeatEntry g
    rw [ENNReal.toReal_mul,Complex.ofReal_mul]
  simp_rw [hFG]
  refine ⟨Complex.ofRealCLM.integrable_comp hG,?_⟩
  rw [integral_complex_ofReal (f := fun y : A ↦ (g y).toReal),
    integral_toReal hg.aemeasurable (Filter.Eventually.of_forall hT),hInt]
  rfl

def ginibreAlternatingCircleHeat {k : ℕ} (t : ℝ≥0) (x z : Fin k → A) : ℂ :=
  (Matrix.of fun i j ↦ ginibreCircleHeatEntry t (x i) (z j)).det

theorem integral_ginibreAlternatingCircleHeat_comp {k : ℕ} (s t : ℝ≥0)
    (hs : 0<s) (ht : 0<t) (x z : Fin k → A) :
    (∫ y : Fin k → A, ginibreAlternatingCircleHeat s x y * ginibreAlternatingCircleHeat t y z
      ∂(Measure.pi fun _ : Fin k ↦ ν)) = (k.factorial:ℂ)*ginibreAlternatingCircleHeat (s+t) x z := by
  let f (i : Fin k) (y : A) := ginibreCircleHeatEntry s (x i) y
  let g (j : Fin k) (y : A) := ginibreCircleHeatEntry t y (z j)
  have h := integral_ginibreAlternatingKernel_comp ν f g
    (fun i j ↦ (ginibreCircleHeatEntry_pair s t hs ht (x i) (z j)).1)
  have hL (y : Fin k → A) : (Matrix.of fun i j ↦ f j (y i)).det =
      ginibreAlternatingCircleHeat s x y := by
    rw [← Matrix.det_transpose]
    rfl
  simp_rw [hL] at h
  have hR (i j : Fin k) : (∫ y, f i y*g j y ∂ν)=ginibreCircleHeatEntry (s+t) (x i) (z j) :=
    (ginibreCircleHeatEntry_pair s t hs ht (x i) (z j)).2
  simp_rw [hR] at h
  exact h

end NHBandPoisson
