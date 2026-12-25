module

public import NHBandPoisson.CrossoverCompactBridgeReturnTest

/-! Proper-prefix expectations under the compact bridge have the
exact normalized return weight under free heat increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "P" => Set.Ioi (0:ℝ)

set_option maxHeartbeats 3500000 in
theorem integral_crossoverCompactBridge_prefix_eq (k m n : ℕ) {t : ℝ} (ht : 0<t)
    (f : (Fin m→G[k])→ℂ) (hf : Measurable f) :
    let r : P := ⟨(n+1:ℝ)*t,mul_pos (by positivity) ht⟩
    let T : P := ⟨((m+n+1:ℕ):ℝ)*t,mul_pos (by positivity) ht⟩
    let μ := Measure.pi (fun _ : Fin m ↦ (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t))
    let P₀ (x : Fin (m+n+1)→G[k]) (i : Fin m) := x (Fin.castSucc (Fin.castAdd n i))
    (∫ x,f (P₀ x) ∂ginibreSpectralHeatBridge k t (m+n)) =
      ∫ y,crossoverCompactBridgeReturnTest k r T (ginibreOrderedFinProduct y)*f y ∂μ := by
  intro r T μ P₀
  have hP : Measurable P₀ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let w : (Fin m→G[k])→ℝ≥0∞ := crossoverCompactBridgeReturnDensity k r.val T.val ∘ ginibreOrderedFinProduct
  have hW : Measurable w :=
    (measurable_crossoverCompactBridgeReturnDensity k r.val T.val).comp (measurable_ginibreOrderedFinProduct _)
  have hMap : (ginibreSpectralHeatBridge k t (m+n)).map P₀=μ.withDensity w :=
    map_crossoverCompactBridge_prefix k m n ht
  rw [← integral_map hP.aemeasurable hf.aestronglyMeasurable,hMap]
  have hFin : ∀ᵐ y ∂μ, w y<⊤ :=
    ae_of_all _ fun _ ↦ lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ginibreSpectralHeatKernel_one_pos (k:=k) _ T.property).ne')
      (ginibreSpectralHeatKernel_ne_top k _ _))
  rw [integral_withDensity_eq_integral_toReal_smul hW hFin f]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change (w x).toReal • f x=crossoverCompactBridgeReturnTest k r T (ginibreOrderedFinProduct x)*f x
    rw [crossoverCompactBridgeReturnTest_eq_density_toReal,Complex.real_smul]
    rfl

set_option maxHeartbeats 4500000 in
theorem integral_crossoverCompactBridge_prefix_eq_of_le
    (k m l : ℕ) (hm : m≤l) {t : ℝ} (ht : 0<t)
    (f : (Fin m→G[k])→ℂ) (hf : Measurable f) :
    let r : P := ⟨((l+1-m:ℕ):ℝ)*t,mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.lt_succ_of_le hm))) ht⟩
    let T : P := ⟨((l+1:ℕ):ℝ)*t,mul_pos (by positivity) ht⟩
    let μ := Measure.pi (fun _ : Fin m ↦ (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t))
    (∫ x,f (x ∘ Fin.castLE (hm.trans (Nat.le_succ _))) ∂ginibreSpectralHeatBridge k t l) =
      ∫ y,crossoverCompactBridgeReturnTest k r T (ginibreOrderedFinProduct y)*f y ∂μ := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  intro r T μ
  have hr : r=⟨(b+1:ℝ)*t,mul_pos (by positivity) ht⟩ := by
    apply Subtype.ext
    change ((m+b+1-m:ℕ):ℝ)*t=(b+1:ℝ)*t
    rw [show m+b+1-m=b+1 by omega,Nat.cast_add,Nat.cast_one]
  rw [hr]
  exact integral_crossoverCompactBridge_prefix_eq k m b ht f hf

end NHBandPoisson
