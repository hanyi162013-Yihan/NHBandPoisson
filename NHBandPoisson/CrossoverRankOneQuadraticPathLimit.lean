module

public import NHBandPoisson.CrossoverRankOneQuadraticPositive
public import NHBandPoisson.CrossoverClosedTangentPathAssembly
public import NHBandPoisson.CrossoverAdditiveFramePathLimit

/-! The first row of the exact quadratic positive frame converges to
the exponential of the scalar Brownian bridge at the crossover time. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "G" => C(unitInterval,ℝ)
local notation "P" => C(unitInterval,Fin 1→Fin 1→ℂ)
local notation "U[" l "]" => GinibreHermitianComponent 1→RingIncrements (l+1)

def crossoverRankOnePositivePath (b : G) : P :=
  ⟨fun t _ _ ↦ (Real.exp (b t):ℂ),continuous_pi fun _ ↦ continuous_pi fun _ ↦
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp b.continuous)⟩

theorem continuous_crossoverRankOnePositivePath : Continuous crossoverRankOnePositivePath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun _ ↦ continuous_pi fun _ ↦
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.eval continuous_snd))

set_option maxHeartbeats 4500000 in
theorem crossoverClosedTangentPrefixPath_rankOne (l : ℕ) (x : U[l]) :
    crossoverClosedTangentPrefixPath 1 l x=
      crossoverPathResample l (crossoverRankOnePositivePath (ringIncrementPathReadout (l+1) (1/2) (x (.inl 0)))) := by
  let y := (ginibreTangentRowSplit 0 l x).1
  let v := crossoverClosedTangentPrefixPath 0 l (ginibreTangentFrozenLeadingComponents y)
  let b := crossoverClosedTangentLastLogPath 0 l x
  let s := crossoverClosedTangentLastShearPath 0 l x
  let e : (Fin 0⊕Fin 1)≃Fin 1 := finSumFinEquiv
  have hLog : b=ringIncrementPathReadout (l+1) (1/2) (x (.inl 0)) := by
    have h := ginibreTangentRowSplit_read x (.inl 0)
    simp only [ginibreTangentRowIndexSplit_diag,Sum.elim_inl] at h
    change ringIncrementPathReadout (l+1) (1/2) (y (.inl (Fin.last 0)))=_
    congr 1
  have hPath : crossoverTriangularExtendPath 0 (v,b,s)=crossoverRankOnePositivePath b := by
    apply ContinuousMap.ext
    intro t
    funext i j
    have hi : i=e (.inr 0) := Fin.ext (by omega)
    have hj : j=e (.inr 0) := Fin.ext (by omega)
    rw [hi,hj]
    let p : Matrix (Fin 0) (Fin 0) ℂ×ℝ×(Fin 0→ℂ) := (fun i j ↦ v t i j,b t,s t)
    change (crossoverTriangularRowMatrix 0 p).submatrix e.symm e.symm (e (.inr 0)) (e (.inr 0))=
      (Real.exp (b t):ℂ)
    simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
    change ((Real.exp (b t):ℂ) • (1:Matrix (Fin 1) (Fin 1) ℂ)) 0 0=(Real.exp (b t):ℂ)
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
  have h := crossoverClosedTangentPrefixPath_succ_eq_resample 0 l x
  change crossoverClosedTangentPrefixPath 1 l x=crossoverPathResample l (crossoverTriangularExtendPath 0 (v,b,s)) at h
  rwa [hPath,hLog] at h

def crossoverQuadraticRankOnePrefixLaw (l : ℕ) (q W : ℝ) : ProbabilityMeasure P :=
  let μ := ginibreFrameQuadraticTangentMeasure 0 l q W
  ProbabilityMeasure.map (⟨μ,by rw [show μ=_ from ginibreFrameQuadraticTangentMeasure_rankOne q W]; infer_instance⟩ :
    ProbabilityMeasure U[l]) (crossoverClosedTangentPrefixPath 1 l)

set_option maxHeartbeats 7200000 in
theorem tendsto_crossoverQuadraticRankOnePrefixLaw
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let F (g : GinibreHermitianComponent 1→G) := crossoverRankOnePositivePath ((1/2:ℝ) • g (.inl 0))
    Tendsto (fun n ↦ crossoverQuadraticRankOnePrefixLaw (l n) (q n) (W n)) atTop
      (𝓝 ((crossoverHermitianComponentBridgeLaw 1 (3*τ/(2*(1-q₀)))).map F)) := by
  intro F
  have hF : Continuous F := continuous_crossoverRankOnePositivePath.comp
    ((continuous_apply (Sum.inl 0 : GinibreHermitianComponent 1)).const_smul (1/2:ℝ))
  let μ (n : ℕ) := (crossoverAdditiveFramePathLaw 1 (l n) (q n) (W n)).map F
  have hWeak := ((ProbabilityMeasure.continuous_map hF).tendsto _).comp
    (tendsto_crossoverAdditiveFramePathLaw 1 q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio)
  have hT := tendsto_crossoverPathResample_law_of_tendsto l hL (μ:=μ) hWeak
  refine hT.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let J := GinibreHermitianComponent 1
  let f (x : U[l n]) (j : J) := ringIncrementPathReadout (l n+1) 1 (x j)
  have hf : Measurable f := (continuous_pi fun j ↦ (continuous_ringIncrementPathReadout _ _).comp (continuous_apply j)).measurable
  have hR := (continuous_crossoverPathResample (E:=Fin 1→Fin 1→ℂ) (l n)).measurable
  change Measure.map (crossoverPathResample (l n)) (Measure.map F
    ((ginibrePositiveFrameTangentGaussian 1 (l n) (q n) (W n)).map f))=
    (ginibreFrameQuadraticTangentMeasure 0 (l n) (q n) (W n)).map (crossoverClosedTangentPrefixPath 1 (l n))
  rw [ginibreFrameQuadraticTangentMeasure_rankOne,Measure.map_map hF.measurable hf,
    Measure.map_map hR (hF.measurable.comp hf)]
  congr 1
  funext x
  have hs : (1/2:ℝ) • f x (.inl 0)=ringIncrementPathReadout (l n+1) (1/2) (x (.inl 0)) := by
    ext t
    simp only [ContinuousMap.smul_apply,smul_eq_mul,f,ringIncrementPathReadout_apply,one_mul]
  simp only [Function.comp_apply,F,hs,crossoverClosedTangentPrefixPath_rankOne]

end NHBandPoisson
