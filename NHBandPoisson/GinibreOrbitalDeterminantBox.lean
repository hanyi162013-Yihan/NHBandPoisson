module

public import NHBandPoisson.GinibreOrbitalInterlacingChart
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Each row of the orbital determinant integrates over its own interlacing interval. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin n
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

def ginibreOrbitalExpMatrix (a x : V) : M :=
  Matrix.of fun i j ↦ Real.exp (x j*a i)

theorem ginibreInterlaceDomain_eq_box (a : Fin (n+1) → ℝ) :
    ginibreInterlaceDomain a = Set.univ.pi (fun i : I ↦ Ioo (a i.castSucc) (a i.succ)) := by
  ext b
  simp [ginibreInterlaceDomain,GinibreStrictInterlace,Set.mem_pi]

theorem integral_ginibreDet_rows (μ : I → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : I → I → ℝ → ℝ) (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ x : V, (Matrix.of fun i j ↦ f i j (x i)).det ∂Measure.pi μ) =
      (Matrix.of fun i j ↦ ∫ t, f i j t ∂μ i).det := by
  classical
  let A (x : V) : M := Matrix.of fun i j ↦ f i j (x i)
  let B : M := Matrix.of fun i j ↦ ∫ t, f i j t ∂μ i
  let c (σ : Equiv.Perm I) : ℝ := ↑(↑(Equiv.Perm.sign σ) : ℤ)
  have hA (x : V) : (A x).det = ∑ σ : Equiv.Perm I, c σ*∏ i, f i (σ i) (x i) := by
    rw [← Matrix.det_transpose (A x),Matrix.det_apply']
    rfl
  have hB : B.det = ∑ σ : Equiv.Perm I, c σ*∏ i, ∫ t, f i (σ i) t ∂μ i := by
    rw [← Matrix.det_transpose B,Matrix.det_apply']
    rfl
  change (∫ x, (A x).det ∂Measure.pi μ)=B.det
  simp_rw [hA]
  rw [hB,integral_finsetSum]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_const_mul,integral_fintype_prod_eq_prod (fun i t ↦ f i (σ i) t)]
  · intro σ _
    exact (Integrable.fintype_prod (fun i ↦ hf i (σ i))).const_mul _

theorem integral_Ioo_ginibreOrbitalExp (l r c : ℝ) (hlr : l≤r) (hc : c≠0) :
    (∫ t in Ioo l r, Real.exp (c*t)) = (Real.exp (c*r)-Real.exp (c*l))/c := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_comp_mul_left Real.exp hc,integral_exp,div_eq_inv_mul,smul_eq_mul]

theorem integral_ginibreOrbitalExpMatrix_interlace (a : Fin (n+1) → ℝ)
    (ha : Monotone a) (x : V) (hx : ∀ j, x j≠0) :
    (∫ b in ginibreInterlaceDomain a, (ginibreOrbitalExpMatrix b x).det) =
      (Matrix.of fun i j ↦
        (Real.exp (x j*a i.succ)-Real.exp (x j*a i.castSucc))/x j).det := by
  rw [ginibreInterlaceDomain_eq_box]
  let μ (i : I) : Measure ℝ := volume.restrict (Ioo (a i.castSucc) (a i.succ))
  have hh : (volume : Measure V).restrict (univ.pi (fun i : I ↦ Ioo (a i.castSucc) (a i.succ))) =
      Measure.pi μ := Measure.restrict_pi_pi (fun _ : I ↦ (volume : Measure ℝ)) _
  rw [hh]
  unfold ginibreOrbitalExpMatrix
  have hF (i j : I) : Integrable (fun t ↦ Real.exp (x j*t)) (μ i) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integral_ginibreDet_rows μ (fun _ j t ↦ Real.exp (x j*t)) hF]
  congr 1
  ext i j
  exact integral_Ioo_ginibreOrbitalExp _ _ _ (ha Fin.castSucc_lt_succ.le) (hx j)

end NHBandPoisson
