module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Positivity

/-! A weighted interval sum is a linear readout of a projection
whose dimension is at most the fixed row dimension. -/

@[expose] public noncomputable section

open scoped InnerProductSpace RealInnerProductSpace NNReal

namespace NHBandPoisson

variable {I U V : Type*} [Fintype I] [DecidableEq I] [Fintype U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "H" => EuclideanSpace ℝ U
local notation "E" => EuclideanSpace ℝ (I × U)

def ginibreIntervalSketch (B : I → V →L[ℝ] H) (s : Finset I) : V →ₗ[ℝ] E where
  toFun v := WithLp.toLp 2 (fun i ↦ if i.1∈s then (B i.1 v) i.2 else 0)
  map_add' x y := by
    ext i
    by_cases hi : i.1∈s <;> simp [hi,map_add]
  map_smul' a x := by
    ext i
    by_cases hi : i.1∈s <;> simp [hi,map_smul]

omit [Fintype I] [Fintype U] [FiniteDimensional ℝ V] in
@[simp] theorem ginibreIntervalSketch_apply (B : I → V →L[ℝ] H) (s : Finset I) (v : V) (i : I × U) :
    ginibreIntervalSketch B s v i=(if i.1∈s then (B i.1 v) i.2 else 0) := rfl

def ginibreIntervalMaximumWeight (B : I → V →L[ℝ] H) (s : Finset I) (v : V) : ℝ≥0 :=
  s.sup (fun i ↦ ‖B i v‖₊)

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℝ V] in
theorem ginibreIntervalMaximumWeight_mono (B : I → V →L[ℝ] H) {s t : Finset I}
    (hst : s⊆t) (v : V) :
    ginibreIntervalMaximumWeight B s v≤ginibreIntervalMaximumWeight B t v :=
  Finset.sup_mono hst

omit [FiniteDimensional ℝ V] in
theorem norm_ginibreIntervalSketch_le (B : I → V →L[ℝ] H) (s : Finset I) (v : V) :
    ‖ginibreIntervalSketch B s v‖≤Real.sqrt (s.card:ℝ)*(ginibreIntervalMaximumWeight B s v:ℝ) := by
  let D := (ginibreIntervalMaximumWeight B s v:ℝ)
  have hD : 0≤D := (ginibreIntervalMaximumWeight B s v).coe_nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  have he (i : I) : (∑ u : U, ((ginibreIntervalSketch B s v) (i,u))^2) =
      if i∈s then ‖B i v‖^2 else 0 := by
    by_cases hi : i∈s
    · simp only [ginibreIntervalSketch_apply,hi,ite_true,EuclideanSpace.real_norm_sq_eq]
    · simp [ginibreIntervalSketch_apply,hi]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have h (i : I) (hi : i∈s) : ‖B i v‖≤D := by
    exact_mod_cast (Finset.le_sup (f:=fun j ↦ ‖B j v‖₊) hi)
  exact (Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2).trans_eq
    (by simp only [Finset.sum_const,nsmul_eq_mul]; rfl)

def ginibreIntervalProjection (B : I → V →L[ℝ] H) (s : Finset I) :
    E →L[ℝ] LinearMap.range (ginibreIntervalSketch B s) :=
  (LinearMap.range (ginibreIntervalSketch B s)).orthogonalProjectionOnto

theorem norm_ginibreIntervalProjection_le (B : I → V →L[ℝ] H) (s : Finset I) :
    ‖ginibreIntervalProjection B s‖≤1 :=
  Submodule.orthogonalProjectionOnto_norm_le _

omit [Fintype I] [Fintype U] in
theorem finrank_ginibreIntervalSketch_range_le (B : I → V →L[ℝ] H) (s : Finset I) :
    Module.finrank ℝ (LinearMap.range (ginibreIntervalSketch B s))≤Module.finrank ℝ V :=
  LinearMap.finrank_range_le _

theorem abs_inner_ginibreIntervalSketch_le (B : I → V →L[ℝ] H) (s : Finset I) (x : E) (v : V) :
    |⟪x, ginibreIntervalSketch B s v⟫_ℝ| ≤
      ‖ginibreIntervalProjection B s x‖*Real.sqrt (s.card:ℝ)*(ginibreIntervalMaximumWeight B s v:ℝ) := by
  let R := LinearMap.range (ginibreIntervalSketch B s)
  let y : R := ⟨ginibreIntervalSketch B s v,LinearMap.mem_range_self _ v⟩
  have he : ⟪ginibreIntervalProjection B s x, y⟫_ℝ=⟪x, ginibreIntervalSketch B s v⟫_ℝ :=
    R.inner_orthogonalProjectionOnto_eq_of_mem_right y x
  rw [← he,mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_ginibreIntervalSketch_le B s v) (norm_nonneg _))

end NHBandPoisson
