module

public import NHBandPoisson.CrossoverFreeDriverPathSplit
public import NHBandPoisson.CrossoverMatrixShearMeshClosure

/-! The split limiting channels have the Brownian time scales of the
diagonal and of each real component of a proper complex row. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "H[" k "]" => (Fin k × Fin 2) → B

theorem map_crossoverBrownianBridgePathLaw_smul {a t : ℝ} (ha : 0 ≤ a) :
    (crossoverBrownianBridgePathLaw t).map (fun f : B ↦ a • f) =
      crossoverBrownianBridgePathLaw (a^2*t) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverBrownianBridgePathLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul a).measurable (continuous_const_smul (Real.sqrt (2*t/3))).measurable]
  have hS : a*Real.sqrt (2*t/3) = Real.sqrt (2*(a^2*t)/3) := by
    rw [show 2*(a^2*t)/3 = a^2*(2*t/3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  congr 1
  funext f
  change a • (Real.sqrt (2*t/3) • f) = _
  rw [smul_smul, hS]

theorem map_crossoverGaussianEndpointLaw_mul {a t : ℝ} (ht : 0 ≤ t) :
    (crossoverGaussianEndpointLaw t).map (fun z : ℝ ↦ a*z) =
      crossoverGaussianEndpointLaw (a^2*t) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change (gaussianReal 0 t.toNNReal).map _ = gaussianReal 0 (a^2*t).toNNReal
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ ht,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) ht)]

theorem map_crossoverBrownianFreeDriverLaw_smul {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (crossoverBrownianFreeDriverLaw t).map (fun f : B ↦ a • f) =
      crossoverBrownianFreeDriverLaw (a^2*t) := by
  let A := crossoverBrownianBridgePathLaw t
  let Z := crossoverGaussianEndpointLaw t
  let f (b : B) := a • b
  let g (z : ℝ) := a*z
  have hf : Measurable f := (continuous_const_smul a).measurable
  have hg : Measurable g := measurable_const.mul measurable_id
  have he : (A.prod Z).map (Prod.map f g) =
      (crossoverBrownianBridgePathLaw (a^2*t)).prod (crossoverGaussianEndpointLaw (a^2*t)) := by
    rw [← ProbabilityMeasure.map_prod_map A Z hf hg,
      show A.map f = _ from map_crossoverBrownianBridgePathLaw_smul ha,
      show Z.map g = _ from map_crossoverGaussianEndpointLaw_mul ht]
  unfold crossoverBrownianFreeDriverLaw
  rw [← he]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hf continuous_openBulkPathFromEndpoint.measurable,
    Measure.map_map continuous_openBulkPathFromEndpoint.measurable (hf.prodMap hg)]
  congr 1
  funext p
  change a • (p.1 + p.2 • unitIntervalTime) = a • p.1 + (a*p.2) • unitIntervalTime
  rw [smul_add,smul_smul]

theorem map_crossoverUnitBrownianOpenPathProductLaw_smul
    (I : Type) [Fintype I] {c : ℝ} (hc : 0 ≤ c) :
    (crossoverUnitBrownianOpenPathProductLaw I).map (fun f : I → B ↦ c • f) =
      ProbabilityMeasure.pi (fun _ : I ↦ crossoverBrownianFreeDriverLaw (c^2)) := by
  have h := map_crossoverBrownianFreeDriverLaw_smul hc (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_one] at h
  have hB : crossoverUnitBrownianOpenPathLaw = crossoverBrownianFreeDriverLaw 1 := rfl
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverUnitBrownianOpenPathProductLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi, hB]
  let μ := (crossoverBrownianFreeDriverLaw 1 : Measure B)
  have hMap := Measure.pi_map_pi (μ := fun _ : I ↦ μ) (f := fun _ b ↦ c • b)
    (fun _ ↦ (continuous_const_smul c : Continuous (fun b : B ↦ c • b)).measurable.aemeasurable)
  change (Measure.pi (fun _ : I ↦ μ)).map (fun (f : I → B) i ↦ c • f i) = _
  rw [hMap]
  congr 1
  funext i
  exact congrArg (fun p : ProbabilityMeasure B ↦ (p : Measure B)) h

theorem map_crossoverFreeDriverPathSplit_brownian
    (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    let A := crossoverBrownianFreeDriverLaw T
    let P (I : Type) [Fintype I] := ProbabilityMeasure.pi (fun _ : I ↦ A)
    (P K[k+1]).map (crossoverFreeDriverPathSplit k) =
      (P K[k]).prod (A.prod (ProbabilityMeasure.pi (fun _ : Fin k × Fin 2 ↦ crossoverBrownianFreeDriverLaw (T/2)))) := by
  intro A P
  classical
  let I := Fin k × Fin 2
  let e := crossoverFrameComponentSplit k
  let P₁ := MeasurableEquiv.piCongrLeft (fun _ : K[k] ⊕ (Fin 1 ⊕ I) ↦ B) e
  let P₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : K[k] ⊕ (Fin 1 ⊕ I) ↦ B)
  let P₃ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ I ↦ B)
  let S := (P₁.trans P₂).trans ((MeasurableEquiv.refl (K[k] → B)).prodCongr P₃)
  let Q := (P K[k]).prod ((P (Fin 1)).prod (P I))
  have hPack : MeasurePreserving S (P K[k+1] : Measure _) (Q : Measure _) := by
    exact ((MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi (fun _ ↦ (A : Measure B)))).comp
      ((measurePreserving_sumPiEquivProdPi (fun _ ↦ (A : Measure B))).comp
        (measurePreserving_piCongrLeft (fun _ ↦ (A : Measure B)) e))
  let m := (Real.sqrt 2)⁻¹
  let f (x : Fin 1 → B) := x 0
  let g (x : I → B) := m • x
  have hf : Measurable f := measurable_pi_apply 0
  have hg : Measurable g := (continuous_const_smul m).measurable
  have hE : (P (Fin 1)).map f = A := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ (A : Measure B)) 0).map_eq
  have hScale : m^2*T = T/2 := by
    dsimp only [m]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hS : A.map (fun x : B ↦ m • x) = crossoverBrownianFreeDriverLaw (T/2) := by
    have h := map_crossoverBrownianFreeDriverLaw_smul (inv_nonneg.mpr (Real.sqrt_nonneg 2)) hT
    rwa [hScale] at h
  have hG : (P I).map g = ProbabilityMeasure.pi (fun _ : I ↦ crossoverBrownianFreeDriverLaw (T/2)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [P, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
    change (Measure.pi (fun _ : I ↦ (A : Measure B))).map (fun (x : I → B) i ↦ m • x i) = _
    rw [Measure.pi_map_pi (f := fun _ x ↦ m • x)
      (fun _ ↦ (continuous_const_smul m : Continuous (fun b : B ↦ m • b)).measurable.aemeasurable)]
    congr 1
    funext i
    exact congrArg (fun p : ProbabilityMeasure B ↦ (p : Measure B)) hS
  have hMap : (P K[k+1]).map S = Q := ProbabilityMeasure.toMeasure_injective hPack.map_eq
  let L := Prod.map (id : (K[k] → B) → (K[k] → B)) (Prod.map f g)
  have hL : Measurable L := measurable_id.prodMap (hf.prodMap hg)
  have hComp : (P K[k+1]).map (crossoverFreeDriverPathSplit k) = Q.map L := by
    rw [← hMap]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hL hPack.measurable]
    congr 1
    funext x
    have hP (j : K[k] ⊕ (Fin 1 ⊕ I)) : P₁ x j = x (e.symm j) := by
      simpa only [Equiv.apply_symm_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ ↦ B) x (e.symm j))
    apply Prod.ext
    · funext a
      exact (hP (.inl a)).symm
    · apply Prod.ext
      · exact (hP (.inr (.inl 0))).symm
      · funext j
        exact congrArg (fun p : B ↦ m • p) (hP (.inr (.inr j))).symm
  rw [hComp]
  unfold Q L
  rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id (hf.prodMap hg),
    ← ProbabilityMeasure.map_prod_map _ _ hf hg, hE, hG,
    show (P K[k]).map id = P K[k] from ProbabilityMeasure.toMeasure_injective Measure.map_id]

end NHBandPoisson
