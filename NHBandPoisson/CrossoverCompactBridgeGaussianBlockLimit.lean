module

public import NHBandPoisson.CrossoverCompactBridgeBlockConcentration
public import NHBandPoisson.CrossoverCompactStandardLogMoments
public import NHBandPoisson.CrossoverFiniteProductScoreMoments

/-! Finite-memory polynomial scores on the actual compact bridge
have deterministic limits given by their independent Gaussian means. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "]" => (Fin k×Fin k→ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 6200000 in
theorem exists_tendsto_measureReal_crossoverCompactBridge_gaussianBlockScore
    (k : ℕ) (hk : 0<k) {δ s T A : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (t a : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hScale : Tendsto (fun n ↦ (l n+1:ℝ)*a n) atTop (𝓝 A))
    (hSmall : Tendsto (fun n ↦ (l n+1:ℝ)*(a n)^2) atTop (𝓝 0)) :
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),0<ε ∧ ε≤δ ∧ Measurable ζ ∧
      (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∀ j : ℕ,0<j → ∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ (N d : ℕ),0<d → ∀ (D : ℝ),0≤D → ∀ (F : (Fin (N+1)→V[k])→ℝ),Continuous F →
      (∀ x,‖F x‖≤D*∑ i,‖x i‖^d) →
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      let P := Measure.pi (fun _ : Fin (N+1) ↦ γ)
      let ν n := ginibreSpectralHeatBridge k (t n) (l n)
      let y n := crossoverCompactStandardizedLog ζ (t n)
      let Y n (x : Fin (l n+1)→G[k]) := if h : N+1≤l n+1 then
        a n*(∑ i,crossoverCyclicBlockScore h (fun z ↦ F (y n ∘ z)) x i) else 0
      ∀ b>0,Tendsto (fun n ↦ (ν n).real {x | b < |Y n x-A*(∫ z,F z ∂P)|}) atTop (𝓝 0) := by
  obtain ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hZ,hMom,hTV⟩ :=
    exists_tendsto_tvDist_crossoverCompactStandardizedHeatLog k hk hδ hs
  refine ⟨ε,ζ,hε,hεδ,hζ,hOdd,hHerm,hLog,hZero,hZ,hMom,?_⟩
  intro N d hd D hD F hF hGrowth γ P ν y Y b hb
  let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k _ (ht n)
  have hy (n : ℕ) : Measurable (y n) := measurable_crossoverCompactStandardizedLog ζ hζ _
  let R n := (η n).map (y n)
  let : ∀ n,IsProbabilityMeasure (R n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hy n).aemeasurable).mpr inferInstance
  obtain ⟨C,hC,hBound⟩ := hMom (2*d) (by omega)
  have hStd : ∀ᶠ n in atTop,MemLp id (2*(d:ℝ≥0∞)) (R n) ∧
      eLpNorm id (2*(d:ℝ≥0∞)) (R n)≤ENNReal.ofReal (2*C) := by
    filter_upwards [ht₀.eventually_le_const zero_lt_one] with n hn
    obtain ⟨hLp,hM⟩ := hBound (t n) (ht n) hn
    have h := memLp_and_eLpNorm_id_crossoverCompactStandardizedLog_map_le (η n) ζ hζ (ht n) hLp hM
    simpa only [R,y,Nat.cast_mul,Nat.cast_ofNat] using h
  have hγ := memLp_id_gaussianPi (I:=Fin k×Fin k) (p:=2*(d:ℝ≥0∞)) (by finiteness)
  have hMean := tendsto_integral_finiteProductScore_of_tvDist (N+1) R γ (hTV t ht ht₀) hd
    (by positivity : 0≤2*C) hD hStd hγ F hF hGrowth
  let B := (D*(N+1:ℝ)*(2*C)^d)^2
  have hBlock : ∀ᶠ n in atTop,
      MemLp F 2 (Measure.pi fun _ : Fin (N+1) ↦ R n) ∧
      (∫ x,(F x)^2 ∂Measure.pi (fun _ : Fin (N+1) ↦ R n))≤B := by
    filter_upwards [hStd] with n hn
    simpa only [B,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      memLp_and_integral_sq_finiteProduct_of_powBound (J:=Fin (N+1)) (R n) hd
        (by positivity : 0≤2*C) hD hn.1 hn.2 F hF.measurable hGrowth
  let f n (z : Fin (N+1)→G[k]) := F (y n ∘ z)
  let Pη n := Measure.pi (fun _ : Fin (N+1) ↦ η n)
  let PR n := Measure.pi (fun _ : Fin (N+1) ↦ R n)
  have hMap (n : ℕ) : MeasurePreserving (fun z : Fin (N+1)→G[k] ↦ y n ∘ z) (Pη n) (PR n) :=
    ⟨measurable_pi_iff.mpr fun j ↦ (hy n).comp (measurable_pi_apply j),
      Measure.pi_map_pi (fun _ ↦ (hy n).aemeasurable)⟩
  have hf (n : ℕ) : Measurable (f n) := hF.measurable.comp (hMap n).measurable
  have hfMom : ∀ᶠ n in atTop,MemLp (f n) 2 (Pη n) ∧ variance (f n) (Pη n)≤B := by
    filter_upwards [hBlock] with n hn
    have hLp : MemLp (f n) 2 (Pη n) := hn.1.comp_measurePreserving (hMap n)
    refine ⟨hLp,(variance_le_expectation_sq hLp.aestronglyMeasurable).trans ?_⟩
    have hI := integral_map (hMap n).aemeasurable (hF.measurable.pow_const 2).aestronglyMeasurable
    rw [(hMap n).map_eq] at hI
    change (∫ x,(F x)^2 ∂PR n)=(∫ z,(f n z)^2 ∂Pη n) at hI
    change (∫ z,(f n z)^2 ∂Pη n)≤B
    rw [← hI]
    exact hn.2
  let m n := (l n+1:ℝ)*a n*(∫ z,f n z ∂Pη n)
  have hm : Tendsto m atTop (𝓝 (A*(∫ z,F z ∂P))) := by
    refine (hScale.mul hMean).congr ?_
    intro n
    have hI := integral_map (hMap n).aemeasurable hF.aestronglyMeasurable
    rw [(hMap n).map_eq] at hI
    exact congrArg (fun z : ℝ ↦ (l n+1:ℝ)*a n*z) hI
  let Z n (x : Fin (l n+1)→G[k]) := if h : N+1≤l n+1 then
    a n*((∑ i,crossoverCyclicBlockScore h (f n) x i)-(l n+1:ℝ)*(∫ z,f n z ∂Pη n)) else 0
  have hZProb : Tendsto (fun n ↦ (ν n).real {x | b/2 < |Z n x|}) atTop (𝓝 0) :=
    tendsto_measureReal_abs_crossoverCompactBridge_block_centered_gt k N l t a ht hT hTime hl hSmall
      f hf (sq_nonneg _) hfMom (b/2) (half_pos hb)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hZProb
  filter_upwards [hl.eventually_ge_atTop N,(Metric.tendsto_nhds.mp hm) (b/2) (half_pos hb)] with n hn hmn
  have hN : N+1≤l n+1 := by omega
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change b < |Y n x-A*(∫ z,F z ∂P)| at hx
  change b/2 < |Z n x|
  have hEq : Z n x=Y n x-m n := by
    simp only [Z,Y,dite_eq_left hN,f,m]
    ring
  rw [hEq,Real.dist_eq] at *
  have hTriangle := abs_sub_le (Y n x) (m n) (A*(∫ z,F z ∂P))
  linarith only [hx,hmn,hTriangle]

end NHBandPoisson
