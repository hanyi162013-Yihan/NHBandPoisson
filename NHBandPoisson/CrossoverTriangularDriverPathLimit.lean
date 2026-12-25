module

public import NHBandPoisson.CrossoverAdditiveFramePathLimit

/-! The additive bridge limits give the diagonal logarithms and
complex lower-triangular shear drivers at the effective time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "P" => C(unitInterval,ℝ)
local notation "F" => Fin k
local notation "K" => GinibreHermitianComponent k
local notation "M" => Matrix F F ℂ

def crossoverTriangularDriverValue (f : K→P) (t : unitInterval) : M :=
  Matrix.of fun i j ↦
    if i = j then (f (.inl i) t/2:ℝ)
    else if h : j < i then
      let p : FlagLowerEntry k := ⟨j,⟨i,h⟩⟩
      (f (.inr (.inl p)) t/Real.sqrt 2:ℝ)+
        Complex.I*(f (.inr (.inr p)) t/Real.sqrt 2:ℝ)
    else 0

theorem continuous_crossoverTriangularDriverValue :
    Continuous (fun p : (K→P)×unitInterval ↦ crossoverTriangularDriverValue p.1 p.2) := by
  have h (i : K) : Continuous (fun p : (K→P)×unitInterval ↦ p.1 i p.2) := by
    have hPair : Continuous (fun p : (K→P)×unitInterval ↦ (p.1 i,p.2)) :=
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact continuous_eval.comp hPair
  apply continuous_matrix
  intro i j
  by_cases hDiag : i = j
  · subst j
    simp only [crossoverTriangularDriverValue,Matrix.of_apply,ite_true]
    exact Complex.continuous_ofReal.comp ((h (.inl i)).div_const 2)
  · by_cases hLow : j < i
    · let p : FlagLowerEntry k := ⟨j,⟨i,hLow⟩⟩
      have hRe := Complex.continuous_ofReal.comp ((h (.inr (.inl p))).div_const (Real.sqrt 2))
      have hIm := Complex.continuous_ofReal.comp ((h (.inr (.inr p))).div_const (Real.sqrt 2))
      simp only [crossoverTriangularDriverValue,Matrix.of_apply,hDiag,hLow,ite_false,dite_eq_left]
      exact hRe.add (continuous_const.mul hIm : Continuous (fun x : (K→P)×unitInterval ↦
        Complex.I*((x.1 (.inr (.inr p)) x.2/Real.sqrt 2:ℝ):ℂ)))
    · simp only [crossoverTriangularDriverValue,Matrix.of_apply,hDiag,hLow,ite_false]
      exact continuous_const

def crossoverTriangularDriverPath (f : K→P) : C(unitInterval,M) :=
  ⟨crossoverTriangularDriverValue f,continuous_crossoverTriangularDriverValue.comp
    (continuous_const.prodMk continuous_id)⟩

theorem continuous_crossoverTriangularDriverPath :
    Continuous (crossoverTriangularDriverPath (k:=k)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_crossoverTriangularDriverValue

theorem tendsto_crossoverAdditiveTriangularDriverPathLaw (k : ℕ)
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0≤τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ (crossoverAdditiveFramePathLaw k (l n) (q n) (W n)).map
      crossoverTriangularDriverPath) atTop
      (𝓝 ((crossoverHermitianComponentBridgeLaw k (3*τ/(2*(1-q₀)))).map
        crossoverTriangularDriverPath)) :=
  (ProbabilityMeasure.continuous_map continuous_crossoverTriangularDriverPath).continuousAt.tendsto.comp
    (tendsto_crossoverAdditiveFramePathLaw k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio)

end NHBandPoisson
