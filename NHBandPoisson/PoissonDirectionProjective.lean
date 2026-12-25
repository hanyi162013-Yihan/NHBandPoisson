module

public import NHBandPoisson.PoissonDirectionChart
public import NHBandPoisson.OpenKernelProjectiveLaw

/-! Returning to Gaussian projective volume yields the clipped moment in
every coordinate of the energy eigenbasis. The nonnegative insertion can
be any diagonal quadratic form, including a single coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


variable {J : Type*} [Fintype J]

def directionTotal (v : J → ℂ) := ∑ j,‖v j‖^2

def directionShare (v : J → ℂ) (i : J) := ‖v i‖^2 / directionTotal v

def directionAverage (b : J → ℝ) (v : J → ℂ) := (∑ j,b j*‖v j‖^2)/directionTotal v

def directionTilt (W : ℕ) (b : J → ℝ) (v : J → ℂ) :=
  Real.exp (-(W:ℝ)*directionAverage b v)

def directionGaussian (J : Type*) [Fintype J] :=
  Measure.pi (fun _ : J ↦ circularGaussian (1/2))

@[fun_prop] theorem measurable_directionAverage (b : J → ℝ) : Measurable (directionAverage b) := by
  unfold directionAverage directionTotal
  fun_prop

@[fun_prop] theorem measurable_directionTilt (b : J → ℝ) : Measurable (directionTilt W b) := by
  unfold directionTilt
  fun_prop

@[fun_prop] theorem measurable_directionShare (i : J) : Measurable (fun v ↦ directionShare v i) := by
  unfold directionShare directionTotal
  fun_prop

variable [DecidableEq J]

private theorem direction_split (i : J) (f : J → ℝ) :
    (∑ j,f j)=f i+∑ j : RowOffPin i,f j.val := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),add_comm]
  congr 1
  have hm : Finset.univ.erase i = Finset.univ.filter (fun j ↦ j ≠ i) := by ext j; simp
  rw [hm]
  simpa using (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun j ↦ j≠i) f).symm

theorem directionShare_chart (i : J) (v : J → ℂ) (hi : v i≠0) :
    directionShare v i = directionChartMass (gaussianProjectiveCoordinate i v) := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hi)
  unfold directionShare directionTotal directionChartMass
  rw [direction_split i]
  simp only [gaussianProjectiveCoordinate,norm_div,div_pow,← Finset.sum_div]
  rw [one_add_div hn.ne']
  simp only [inv_div]

theorem directionAverage_chart (i : J) (v : J → ℂ) (hi : v i≠0) (b : J → ℝ) :
    directionAverage b v = directionChartEnergy (b i) (fun j ↦ b j.val)
      (gaussianProjectiveCoordinate i v) := by
  rw [directionChartEnergy,← directionShare_chart i v hi]
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hi)
  unfold directionAverage directionShare directionChartForm
  rw [direction_split i]
  simp only [gaussianProjectiveCoordinate,norm_div,div_pow,← mul_div_assoc,← Finset.sum_div]
  rw [add_mul,div_mul_cancel₀ _ hn.ne']

theorem directionGaussian_chart (i : J) {H : ℝ → ℝ → ℝ → ℝ≥0∞}
    {b g : J → ℝ} (hH : Measurable (fun x : ℝ × ℝ × ℝ ↦ H x.1 x.2.1 x.2.2)) :
    (∫⁻ v, H (directionShare v i) (directionAverage b v) (directionAverage g v)
      ∂directionGaussian J) =
    gaussianProjectiveChartConstant (Fintype.card (RowOffPin i)) *
      ∫⁻ x : RowOffPin i → ℂ, ENNReal.ofReal (directionChartMass x^(Fintype.card (RowOffPin i)+1)) *
        H (directionChartMass x) (directionChartEnergy (b i) (fun j ↦ b j.val) x)
          (directionChartEnergy (g i) (fun j ↦ g j.val) x) := by
  let P (x : RowOffPin i → ℂ) :=
    H (directionChartMass x) (directionChartEnergy (b i) (fun j ↦ b j.val) x)
      (directionChartEnergy (g i) (fun j ↦ g j.val) x)
  have hP : Measurable P := hH.comp (measurable_directionChartMass.prodMk
    ((measurable_directionChartEnergy _ _).prodMk (measurable_directionChartEnergy _ _)))
  refine Eq.trans ?_ (lintegral_gaussianProjectiveCoordinate i hP)
  apply lintegral_congr_ae
  filter_upwards [ae_gaussianProjectiveAmbient_coords_ne_zero (I:=J)] with v hv
  rw [directionShare_chart i v (hv i),directionAverage_chart i v (hv i),
    directionAverage_chart i v (hv i)]
 
set_option maxHeartbeats 800000 in
theorem directionGaussian_coordinate {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (b g : J → ℝ) (hb : ∀ i,0≤b i) (hg : ∀ i,0≤g i)
    (hw : W ≤ Fintype.card J+1) (i : J) :
    (∫⁻ v, if directionAverage b v ≤ 1-c then ENNReal.ofReal
      ((W:ℝ)*directionShare v i*(directionTilt W b v*directionAverage g v))
      else 0 ∂directionGaussian J) ≤
    ENNReal.ofReal (directionBound c) * ∫⁻ v,
      ENNReal.ofReal (directionTilt W b v*directionAverage g v) ∂directionGaussian J := by
  let A (s E G : ℝ) := if E ≤ 1-c then
    ENNReal.ofReal ((W:ℝ)*s*(Real.exp (-(W:ℝ)*E)*G)) else 0
  let B (_ E G : ℝ) := ENNReal.ofReal (Real.exp (-(W:ℝ)*E)*G)
  have hA : Measurable (fun x : ℝ × ℝ × ℝ ↦ A x.1 x.2.1 x.2.2) := by
    unfold A
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have hB : Measurable (fun x : ℝ × ℝ × ℝ ↦ B x.1 x.2.1 x.2.2) := by unfold B; fun_prop
  let m := Fintype.card (RowOffPin i)
  let a (j : RowOffPin i) := b j.val
  let d (j : RowOffPin i) := g j.val
  let R (x : RowOffPin i → ℂ) := ENNReal.ofReal (directionChartMass x^(m+1))
  let E := directionChartEnergy (b i) a
  let G := directionChartEnergy (g i) d
  let P (x : RowOffPin i → ℂ) := directionChartWeight W (b i) a x * directionChartForm (g i) d x
  have ha (x : RowOffPin i → ℂ) : R x*A (directionChartMass x) (E x) (G x) =
      if E x ≤ 1-c then ENNReal.ofReal ((W:ℝ)*directionChartMass x*P x) else 0 := by
    have hx := (directionChartMass_mem x).1
    unfold A R
    split
    · rw [← ENNReal.ofReal_mul (by positivity)]
      unfold P directionChartWeight E G directionChartEnergy m
      congr 1
      ring
    · exact mul_zero _
  have hb' (x : RowOffPin i → ℂ) : R x*B (directionChartMass x) (E x) (G x) =
      ENNReal.ofReal (P x) := by
    have hx := (directionChartMass_mem x).1
    unfold B R
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold P directionChartWeight E G directionChartEnergy m
    congr 1
    ring
  have hm : W ≤ m+2 := by
    have hcard : m=Fintype.card J-1 := by
      simp [m,Fintype.card_subtype_compl]
    omega
  have h := directionChart_moment hc hc' (hb i) a (hg i) (g:=d) (fun j ↦ hg j.val) hm
  refine le_trans (le_of_eq (directionGaussian_chart i (H:=A) (b:=b) (g:=g) hA)) ?_
  refine le_trans ?_ (le_of_eq (congrArg (ENNReal.ofReal (directionBound c) * ·)
    (directionGaussian_chart i (H:=B) (b:=b) (g:=g) hB).symm))
  change gaussianProjectiveChartConstant m * (∫⁻ x, R x*A (directionChartMass x) (E x) (G x)) ≤
    _ * (gaussianProjectiveChartConstant m * ∫⁻ x, R x*B (directionChartMass x) (E x) (G x))
  simp_rw [ha,hb']
  rw [mul_left_comm (ENNReal.ofReal (directionBound c))]
  exact mul_le_mul_of_nonneg_left h bot_le

end NHBandPoisson

