module

public import NHBandPoisson.UnitDyadicLinearInterpolation
public import NHBandPoisson.UnitDyadicPathLaw
public import NHBandPoisson.TightContinuousPathLaws

/-! Dyadic interpolation is a contraction from the finite observation
vector to continuous paths and converges uniformly on each path. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace NHBandPoisson

@[simp] theorem unitDyadicIndex_grid (m : ℕ) (i : Fin (2^m+1)) :
    unitDyadicIndex m (unitDyadicGrid m i) = i := by
  apply Fin.ext
  change ⌊(2:ℝ)^m*(unitDyadicGrid m i:ℝ)⌋₊ = i.val
  rw [unitDyadicGrid_val,show (2:ℝ)^m*((i.val:ℝ)/(2:ℝ)^m) = (i.val:ℝ) by field_simp,
    Nat.floor_natCast]

def unitDyadicGridInterpolant (m : ℕ) (v : Fin (2^m+1) → ℝ) : C(unitInterval, ℝ) :=
  unitDyadicLinearInterpolant m (fun t ↦ v (unitDyadicIndex m t))

private theorem norm_unitDyadicGridInterpolant_le (m : ℕ) (v : Fin (2^m+1) → ℝ) :
    ‖unitDyadicGridInterpolant m v‖ ≤ ‖v‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  have h := abs_unitDyadicLinearInterpolant_sub_le
    (m:=m) (x:=fun t ↦ v (unitDyadicIndex m t)) (f:=0) (ε:=‖v‖) (η:=0)
    (fun u ↦ by
      simp only [ContinuousMap.zero_apply,sub_zero,← Real.norm_eq_abs]
      exact norm_le_pi_norm v (unitDyadicIndex m u))
    (fun _ _ _ ↦ by simp) t
  simpa only [unitDyadicGridInterpolant,ContinuousMap.zero_apply,sub_zero,add_zero,Real.norm_eq_abs] using h

def unitDyadicGridInterpolateCLM (m : ℕ) : (Fin (2^m+1) → ℝ) →L[ℝ] C(unitInterval, ℝ) :=
  (show (Fin (2^m+1) → ℝ) →ₗ[ℝ] C(unitInterval, ℝ) from
   { toFun := unitDyadicGridInterpolant m
     map_add' := by
       intro x y
       ext t
       simp only [unitDyadicGridInterpolant,ContinuousMap.add_apply,unitDyadicLinearInterpolant_eq,Pi.add_apply]
       ring
     map_smul' := by
       intro a x
       ext t
       simp only [unitDyadicGridInterpolant,ContinuousMap.smul_apply,unitDyadicLinearInterpolant_eq,Pi.smul_apply,
         RingHom.id_apply,smul_eq_mul]
       ring }).mkContinuous 1 fun v ↦ by
       change ‖unitDyadicGridInterpolant m v‖ ≤ 1*‖v‖
       rw [one_mul]
       exact norm_unitDyadicGridInterpolant_le m v

theorem norm_unitDyadicGridInterpolateCLM_le (m : ℕ) (v : Fin (2^m+1) → ℝ) :
    ‖unitDyadicGridInterpolateCLM m v‖ ≤ ‖v‖ :=
  norm_unitDyadicGridInterpolant_le m v

def unitDyadicPathEvalCLM (m : ℕ) : C(unitInterval, ℝ) →L[ℝ] (Fin (2^m+1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousMap.evalCLM ℝ (unitDyadicGrid m i)

theorem norm_unitDyadicPathEvalCLM_le (m : ℕ) (f : C(unitInterval, ℝ)) :
    ‖unitDyadicPathEvalCLM m f‖ ≤ ‖f‖ := by
  rw [← dist_zero_right]
  apply (dist_pi_le_iff (norm_nonneg _)).mpr
  intro i
  change dist (f (unitDyadicGrid m i)) 0 ≤ _
  rw [dist_zero_right]
  exact f.norm_coe_le_norm _

theorem unitDyadicGridInterpolateCLM_eval_eq (m : ℕ) (f : C(unitInterval, ℝ)) :
    unitDyadicGridInterpolateCLM m (unitDyadicPathEvalCLM m f) =
      unitDyadicLinearInterpolant m f := by
  ext t
  change unitDyadicLinearInterpolant m (fun u ↦ f (unitDyadicGrid m (unitDyadicIndex m u))) t =
    unitDyadicLinearInterpolant m f t
  simp only [unitDyadicLinearInterpolant_eq,clampedDyadicGrid,unitDyadicIndex_grid]

theorem tendsto_unitDyadicGridInterpolateCLM_eval (f : C(unitInterval, ℝ)) :
    Tendsto (fun m ↦ unitDyadicGridInterpolateCLM m (unitDyadicPathEvalCLM m f)) atTop (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hM⟩ := exists_path_modulus_on_compact (isCompact_singleton (x:=f)) (half_pos hε)
  have hMesh : Tendsto (fun m : ℕ ↦ ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  filter_upwards [hMesh.eventually (gt_mem_nhds hδ)] with m hm
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.dist_le (half_pos hε).le).mpr
  intro t
  rw [unitDyadicGridInterpolateCLM_eval_eq,Real.dist_eq]
  have h := abs_unitDyadicLinearInterpolant_sub_le (m:=m) (x:=f) (f:=f) (ε:=0) (η:=ε/2)
    (fun _ ↦ by simp) (fun u v huv ↦ (hM f (mem_singleton _) u v (huv.trans_lt hm)).le) t
  simpa only [zero_add] using h

end NHBandPoisson
