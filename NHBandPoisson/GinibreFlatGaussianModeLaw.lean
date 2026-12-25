module

public import NHBandPoisson.GinibreFlatGaussianConditional
public import NHBandPoisson.DependentRowProduct

/-! Independent Gaussian matrix entries split into the constant and nonconstant site modes. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal

namespace NHBandPoisson

variable {l k : ℕ}
local notation "F" => Fin k
local notation "Site" => Fin (l+1)
local notation "P" => F × F
local notation "K" => Fin l × P
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix P Site ℂ

def ginibreFlatGaussianRows (g : Site × P → ℂ) : A :=
  Matrix.of fun p i ↦ g (i,p)

theorem measurePreserving_ginibreFlatGaussianRows (σ : ℝ≥0) :
    MeasurePreserving (ginibreFlatGaussianRows (l:=l) (k:=k))
      (Measure.pi (fun _ : Site × P ↦ circularGaussian σ))
      (circularGaussianRowArrayLaw P Site σ) := by
  let μ := circularGaussian σ
  have hc := measurePreserving_curry_const (I:=P) (J:=Site) μ
  have hs := measurePreserving_piCongrLeft (fun _ : P × Site ↦ μ) (Equiv.prodComm Site P)
  exact hc.comp hs

theorem measurePreserving_ginibreAssembleSiteModes (σ : ℝ≥0) :
    MeasurePreserving (fun a : M × (K → ℂ) ↦ ginibreAssembleSiteModes a.1 a.2)
      ((circularGaussianRowArrayLaw F F σ).prod (Measure.pi fun _ : K ↦ circularGaussian σ))
      (circularGaussianRowArrayLaw P Site σ) := by
  let μ := circularGaussian σ
  let ν := Measure.pi (fun _ : P ↦ μ)
  let c := MeasurableEquiv.curry Site P ℂ
  let c₀ := MeasurableEquiv.curry F F ℂ
  let c₁ := MeasurableEquiv.curry (Fin l) P ℂ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Site ↦ P → ℂ) (0:Site)
  have hc := (measurePreserving_curry_const (I:=Site) (J:=P) μ).symm c
  have h₀ := (measurePreserving_curry_const (I:=F) (J:=F) μ).symm c₀
  have h₁ := measurePreserving_curry_const (I:=Fin l) (J:=P) μ
  have he := (measurePreserving_piFinSuccAbove (fun _ : Site ↦ ν) 0).symm e
  have h := (measurePreserving_ginibreFlatGaussianRows (l:=l) (k:=k) σ).comp
    (hc.comp (he.comp (h₀.prod h₁)))
  change MeasurePreserving
    (fun a : (F → F → ℂ) × (K → ℂ) ↦ ginibreAssembleSiteModes a.1 a.2)
    ((circularGaussianRowArrayLaw F F σ).prod (Measure.pi fun _ : K ↦ circularGaussian σ))
    (circularGaussianRowArrayLaw P Site σ)
  have hh : (fun a : (F → F → ℂ) × (K → ℂ) ↦ ginibreAssembleSiteModes a.1 a.2) =
      ginibreFlatGaussianRows ∘ c.symm ∘ e.symm ∘ Prod.map c₀.symm c₁ := by
    funext a
    ext ⟨u,v⟩ j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [ginibreAssembleSiteModes,ginibreFlatGaussianRows,Function.comp_def,c,c₀,c₁,e]
    · simp [ginibreAssembleSiteModes,ginibreFlatGaussianRows,Function.comp_def,c,c₀,c₁,e]
  rw [hh]
  exact h

end NHBandPoisson
