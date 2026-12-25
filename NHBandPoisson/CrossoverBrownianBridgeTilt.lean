module

public import NHBandPoisson.CrossoverGaussianTilt
public import NHBandPoisson.UnitDyadicPathLaw
public import NHBandPoisson.UnitIntervalBridgeCovarianceIntegral

/-! Exponential tilting by a bridge increment translates the entire
path by the covariance difference in Theorem 16.1. The proof uses
finite-dimensional Gaussian tilting and uniqueness on dyadic grids. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)
local notation "K" => unitIntervalBridgeCovarianceKernel

def crossoverBridgeCovariance {n : ℕ} (T : ℝ) (u : Fin n → unitInterval) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ T*K (u i) (u j)

def HasCrossoverBrownianBridgeMarginals (T : ℝ) (μ : Measure P) : Prop :=
  ∀ (n : ℕ) (u : Fin (n+1) → unitInterval),
    (crossoverBridgeCovariance T u).PosSemidef ∧
      μ.map (fun f ↦ WithLp.toLp 2 (fun i ↦ f (u i)))=
        multivariateGaussian 0 (crossoverBridgeCovariance T u)

def crossoverBridgeDrift (T : ℝ) (s t : unitInterval) : P :=
  ⟨fun u ↦ T*(K u s-K u t),continuous_const.mul
    ((continuous_unitIntervalBridgeCovarianceKernel.comp (continuous_subtype_val.prodMk continuous_const)).sub
      (continuous_unitIntervalBridgeCovarianceKernel.comp (continuous_subtype_val.prodMk continuous_const)))⟩

private theorem crossoverBridgeTilt_map_eval (T : ℝ) (μ : Measure P)
    (hμ : HasCrossoverBrownianBridgeMarginals T μ) (s t : unitInterval)
    {n : ℕ} (u : Fin n → unitInterval) :
    (μ.tilted (fun f ↦ f s-f t)).map (fun f i ↦ f (u i))=
      (μ.map (fun f ↦ f+crossoverBridgeDrift T s t)).map (fun f i ↦ f (u i)) := by
  let ts : Fin (n+2) → unitInterval := Fin.cons s (Fin.cons t u)
  let E := EuclideanSpace ℝ (Fin (n+2))
  let A := crossoverBridgeCovariance T ts
  let G (f : P) : E := WithLp.toLp 2 (fun i ↦ f (ts i))
  let C (x : E) (i : Fin n) : ℝ := x.ofLp i.succ.succ
  let D := crossoverBridgeDrift T s t
  let v : Fin (n+2) → ℝ := Pi.single 0 1-Pi.single 1 1
  let φ (x : E) := v ⬝ᵥ x.ofLp
  let Δ (x : E) := x+WithLp.toLp 2 (A *ᵥ v)
  have hG : Measurable G :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+2) ↦ ℝ)).symm.continuous.measurable.comp
      ((continuous_pi fun i ↦ continuous_eval_const (ts i)).measurable)
  have hC : Measurable C :=
    ((continuous_pi fun i : Fin n ↦ continuous_apply i.succ.succ).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+2) ↦ ℝ)).continuous).measurable
  have hD : Measurable (fun f : P ↦ f+D) := (continuous_id.add continuous_const).measurable
  have hΔ : Measurable Δ := (continuous_id.add continuous_const).measurable
  have hφ : Measurable φ := by
    have he (x : E) : φ x=x.ofLp 0-x.ofLp 1 := by
      simp only [φ,v,sub_dotProduct,single_one_dotProduct]
    rw [funext he]
    exact (((continuous_apply (0:Fin (n+2))).sub (continuous_apply 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+2) ↦ ℝ)).continuous).measurable
  have hEval : (fun (f : P) i ↦ f (u i))=C ∘ G := by
    funext f i
    rfl
  have hφG : (fun f : P ↦ f s-f t)=φ ∘ G := by
    funext f
    simp only [Function.comp_apply,φ,v,sub_dotProduct,single_one_dotProduct]
    rfl
  have hShift : C ∘ Δ ∘ G = (fun (f : P) i ↦ f (u i)) ∘ (fun f ↦ f+D) := by
    funext f i
    change f (u i)+(A *ᵥ v) i.succ.succ=f (u i)+D (u i)
    congr 1
    simp only [v,Matrix.mulVec_sub,Matrix.mulVec_single_one,Pi.sub_apply,Matrix.col_apply]
    change T*K (u i) s-T*K (u i) t=T*(K (u i) s-K (u i) t)
    ring
  obtain ⟨hA,hGaussian⟩ := hμ (n+1) ts
  have hGau : μ.map G=multivariateGaussian 0 A := hGaussian
  calc
    _ = ((μ.map G).tilted φ).map C := by
      rw [hEval,hφG,← Measure.map_map hC hG,map_crossoverTilt_comp_eq_tilted_map μ hG hφ]
    _ = ((μ.map G).map Δ).map C := by
      rw [hGau]
      exact congrArg (fun ρ : Measure E ↦ ρ.map C)
        (multivariateGaussian_zero_tilted_linear_of_posSemidef hA v)
    _ = _ := by
      rw [Measure.map_map hΔ hG,Measure.map_map hC (hΔ.comp hG),Measure.map_map
        ((continuous_pi fun i ↦ continuous_eval_const (u i)).measurable) hD,hShift]

theorem crossoverBrownianBridge_tilted_increment (T : ℝ) (μ : ProbabilityMeasure P)
    (hμ : HasCrossoverBrownianBridgeMarginals T μ) (s t : unitInterval) :
    (μ : Measure P).tilted (fun f ↦ f s-f t)=
      (μ : Measure P).map (fun f ↦ f+crossoverBridgeDrift T s t) := by
  let ν := (μ : Measure P).tilted (fun f ↦ f s-f t)
  let R (f : P) := f+crossoverBridgeDrift T s t
  have hR : Measurable R := (continuous_id.add continuous_const).measurable
  let _ : IsProbabilityMeasure ((μ : Measure P).map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have hGrid (m : ℕ) : ν.map (unitDyadicPathEval m)=
      ((μ : Measure P).map R).map (unitDyadicPathEval m) :=
    crossoverBridgeTilt_map_eval T μ hμ s t (unitDyadicGrid m)
  have hν : IsProbabilityMeasure ν := by
    constructor
    have h := congrArg (fun ρ : Measure (Fin (2^0+1) → ℝ) ↦ ρ Set.univ) (hGrid 0)
    simp only [Measure.map_apply (continuous_unitDyadicPathEval 0).measurable MeasurableSet.univ,
      Set.preimage_univ] at h
    exact h.trans measure_univ
  let ν₀ : ProbabilityMeasure P := ⟨ν,hν⟩
  let ν₁ : ProbabilityMeasure P := ⟨(μ : Measure P).map R,inferInstance⟩
  have he : ν₀=ν₁ := by
    apply probabilityMeasure_eq_of_unitDyadicPathEval
    intro m
    apply ProbabilityMeasure.toMeasure_injective
    exact hGrid m
  exact congrArg (fun ρ : ProbabilityMeasure P ↦ (ρ : Measure P)) he

end NHBandPoisson
