module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderLimit
public import NHBandPoisson.CrossoverArcMeshLeftRule
public import NHBandPoisson.CrossoverArcZeroResponse

/-! At zero coupling the two sampled fields separate into left
endpoint sums, so the bordered determinant still has a pointwise limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem crossoverArcEulerTransfer_zero (δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    crossoverArcEulerTransfer 0 0 δ p q n=1 := by
  have h : crossoverArcBipartiteCoupling 0 0=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [crossoverArcEulerTransfer,h,zero_mul,smul_zero,add_zero,one_mul,ih]

theorem det_crossoverArcEulerCausalBorder_zero (δ : ℂ) (p q : ℕ→ℂ) (n : ℕ) :
    (crossoverArcEulerCausalBorder 0 0 δ p q n).det=
      (δ*∑ j ∈ Finset.range n,p j)*(δ*∑ j ∈ Finset.range n,q j) := by
  rw [det_crossoverArcEulerCausalBorder]
  unfold crossoverArcEulerReadout
  simp only [crossoverArcEulerTransfer_zero,mul_one]
  have h : (δ • ∑ j ∈ Finset.range n, Matrix.diagonal ![p j,q j])=
      Matrix.diagonal ![δ*∑ j ∈ Finset.range n,p j,δ*∑ j ∈ Finset.range n,q j] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  rw [h,det_diagonal,Fin.prod_univ_two]
  rfl

theorem tendsto_det_crossoverArcBridgeMeshBorder_zero (d : ℝ) (m : ℤ) (f : P×P) :
    Tendsto (fun n ↦ (crossoverArcBridgeMeshBorder 0 0 d m f n).det) atTop
      (𝓝 (crossoverArcBridgeResponse 0 0 d m f)) := by
  let q (t : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f t)
  let qInv (t : ℝ) := Complex.exp (-crossoverArcBridgePhaseOnLine m f t)
  let p (t : ℝ) := crossoverArcIntervalMark d t*qInv t
  have hQ : Continuous q := Complex.continuous_exp.comp (continuous_crossoverArcBridgePhaseOnLine m f)
  have hInv : Continuous qInv :=
    Complex.continuous_exp.comp (continuous_crossoverArcBridgePhaseOnLine m f).neg
  have hP : Measurable p := (measurable_crossoverArcIntervalMark d).mul hInv.measurable
  obtain ⟨B,_,hQb,hPb⟩ := exists_crossoverArcBridgeFields_bound m (crossoverArcIntervalMark d) f
    (fun x _ ↦ norm_crossoverArcIntervalMark_le_one d x)
  have hPc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt p t := by
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1)),
      ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) d)] with t ht htd
    exact (continuousAt_crossoverArcIntervalMark_of_pos ht.1 htd).mul hInv.continuousAt
  have hLP := tendsto_crossoverArcMeshLeftRule p hP hPb hPc
  have hLQ := tendsto_crossoverArcMeshLeftRule q hQ.measurable hQb
    (Eventually.of_forall fun _ ↦ hQ.continuousAt)
  change Tendsto (fun n : ℕ ↦ (crossoverArcEulerCausalBorder 0 0 ((1/(n+1):ℝ):ℂ)
    (p ∘ crossoverArcMeshTime n) (q ∘ crossoverArcMeshTime n) (n+1)).det) atTop
    (𝓝 (crossoverArcBipartiteResponse 0 0 p q))
  rw [crossoverArcBipartiteResponse_zero_eq_product p q
    (intervalIntegrable_crossoverArcIntervalMark_mul d qInv hInv 1) (hQ.intervalIntegrable 0 1)]
  simp_rw [det_crossoverArcEulerCausalBorder_zero,Function.comp_apply]
  simpa only [Complex.real_smul] using hLP.mul hLQ

end NHBandPoisson
