module

public import NHBandPoisson.CrossoverCompactClosedSectorIntegral
public import NHBandPoisson.CrossoverCompactAngularSectorRotation

/-! A cyclic change of cut puts any nonempty angular defect set
in the setting of the closed-sector integral estimate. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k + 1))
local notation "K[" k "]" => GinibreHermitianComponent (k + 1)

set_option maxHeartbeats 6000000 in
theorem exists_crossoverCompactAngularDefectSector_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q C C₀ W₀ a : ℝ, 0 < q ∧ 0 < C ∧ 0 < C₀ ∧ 0 < W₀ ∧ 0 < a ∧
      ∀ (n W : ℕ), 3 ≤ n + 1 → W₀ ≤ (W : ℝ) →
      ∀ (D : Finset (Fin (n + 1))), D.Nonempty →
      let d := Fintype.card K[k]
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let Z := (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 (W:ℝ) y)^d
      let P := ENNReal.ofReal (Real.sqrt ((min ((1 : ℝ)/9) a)⁻¹ ^ (3*D.card)))^d
      let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n+1 : ℝ)/W))^d
      (∫⁻ x : Fin n → U[k], crossoverCompactClosedDefectAngularWeight D W c q x
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (Real.exp (-c * (W : ℝ) * q)) *
        (V⁻¹ * (ENNReal.ofReal (C₀ * Real.exp (-(c/2)*(W:ℝ)*q)) * θ⁻¹)^(D.card-1) *
          ENNReal.ofReal (Real.exp (C * ((n+1 : ℝ)/W))) * P * R * (θ^n * Z)) := by
  obtain ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,H⟩ :=
    exists_crossoverCompactClosedDefectAngularIntegral_le k hc
  refine ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,?_⟩
  intro n W hL hW D hD
  obtain ⟨i,hi⟩ := hD
  let s := i - Fin.last n
  let e := finCycle s
  let D' := D.map e.symm.toEmbedding
  have hLast : e (Fin.last n) = i := by
    simp only [e, s, finCycle_apply]
    abel
  have hD' : Fin.last n ∈ D' := by simpa [D',hLast] using hi
  let μ := Measure.pi (fun _ : Fin n => complexUnitaryHaar (Fin (k+1)))
  let f := crossoverCompactAngularSectorEnvelope (k := k) D' W c q
  have hf : Measurable f := measurable_crossoverCompactAngularSectorEnvelope D' W c q
  have hRot : (∫⁻ x : Fin n → U[k], crossoverCompactClosedDefectAngularWeight D W c q x ∂μ) =
      ∫⁻ x : Fin n → U[k], crossoverCompactClosedDefectAngularWeight D' W c q x ∂μ := by
    simp_rw [crossoverCompactClosedDefectAngularWeight_eq_increments hL]
    calc
      _ = ∫⁻ x : Fin n → U[k], f (ginibreClosedIncrements x ∘ e) ∂μ := by
        exact lintegral_congr fun x =>
          (crossoverCompactAngularSectorEnvelope_rotate s D W c q (ginibreClosedIncrements x)).symm
      _ = _ := lintegral_crossoverCompactClosedIncrements_cycle (k+1) n s f hf
  rw [hRot]
  simpa only [D', Finset.card_erase_of_mem hD', Finset.card_map] using H n W hL hW D' hD'

end NHBandPoisson
