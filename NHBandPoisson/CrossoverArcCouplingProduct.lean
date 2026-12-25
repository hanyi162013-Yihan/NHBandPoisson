module

public import NHBandPoisson.CrossoverArcEulerCouplingRescale
public import NHBandPoisson.CrossoverArcEulerFieldGauge

/-! The arc determinant depends on the two coupling entries only
through their product. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)

theorem crossoverArcSampledPathBorder_inverseFieldGauge (r s c : ℂ)
    (hCouple : r*s≠0 ∨ (r=0 ∧ s=0)) (hc : c≠0) (d : ℝ) (x : PC×PC) (n : ℕ) :
    crossoverArcSampledPathBorder r s d (c • x.1,c⁻¹ • x.2) n=
      crossoverArcSampledPathBorder r s d x n := by
  let t := crossoverArcMeshTime n
  let f (j : ℕ) := crossoverArcSampledPathFields d x (t j)
  have hP (j : ℕ) :
      (crossoverArcSampledPathFields d (c • x.1,c⁻¹ • x.2) (t j)).1=c*(f j).1 := by
    simp only [crossoverArcSampledPathFields,f,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  have hQ (j : ℕ) :
      (crossoverArcSampledPathFields d (c • x.1,c⁻¹ • x.2) (t j)).2=c⁻¹*(f j).2 := rfl
  change (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
    (fun j ↦ (crossoverArcSampledPathFields d (c • x.1,c⁻¹ • x.2) (t j)).1)
    (fun j ↦ (crossoverArcSampledPathFields d (c • x.1,c⁻¹ • x.2) (t j)).2) (n+1)).det=
      (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
        (fun j ↦ (f j).1) (fun j ↦ (f j).2) (n+1)).det
  rw [funext hP,funext hQ]
  exact det_crossoverArcEulerCausalBorder_fieldGauge r s _ c hc _ _ _ hCouple

theorem crossoverArcSampledPathBorder_eq_of_coupling_product
    (r s u v : ℂ) (hrs : r*s≠0) (h : u*v=r*s) (d : ℝ) (x : PC×PC) (n : ℕ) :
    crossoverArcSampledPathBorder u v d x n=crossoverArcSampledPathBorder r s d x n := by
  have hr : r≠0 := left_ne_zero_of_mul hrs
  have hs : s≠0 := right_ne_zero_of_mul hrs
  have hv : v≠0 := right_ne_zero_of_mul (h.symm ▸ hrs)
  have hc : v/s≠0 := div_ne_zero hv hs
  have hScale : (v/s)*(u/r)=1 := by
    rw [div_mul_div_comm,mul_comm v u,mul_comm s r,h,div_self hrs]
  have hInv : u/r=(v/s)⁻¹ := by
    apply mul_left_cancel₀ hc
    rw [hScale,mul_inv_cancel₀ hc]
  have he := crossoverArcSampledPathBorder_rescaleCoupling r s u v hr hs d x n
  rw [hScale,one_mul,hInv,crossoverArcSampledPathBorder_inverseFieldGauge r s _ (Or.inl hrs) hc] at he
  exact he.symm

theorem crossoverArcPathResponse_eq_of_coupling_product
    (r s u v : ℂ) (hrs : r*s≠0) (h : u*v=r*s) (d : ℝ) (x : PC×PC) :
    crossoverArcPathResponse u v d x=crossoverArcPathResponse r s d x := by
  have huv : u*v≠0 := h.symm ▸ hrs
  have h₁ := tendsto_crossoverArcSampledPathBorder u v huv d id tendsto_id
    (tendsto_const_nhds (x:=x))
  have h₂ := tendsto_crossoverArcSampledPathBorder r s hrs d id tendsto_id
    (tendsto_const_nhds (x:=x))
  simp only [id_eq] at h₁ h₂
  simp_rw [crossoverArcSampledPathBorder_eq_of_coupling_product r s u v hrs h] at h₁
  exact tendsto_nhds_unique h₁ h₂

end NHBandPoisson
