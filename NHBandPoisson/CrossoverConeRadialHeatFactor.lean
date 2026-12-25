module

public import NHBandPoisson.CrossoverConeWeylRadialLaw
public import NHBandPoisson.CrossoverConeWeylRatio
public import NHBandPoisson.CrossoverConeOrbitalContinuity

/-! Relative to the Weyl radial volume, the candidate heat kernel has
a continuous divided factor. At the coincident origin it reduces to
the Gaussian closure penalty of the Weyl drift. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace NHBandPoisson

def crossoverConeRadialHeatFactor {k : ℕ} (T : ℝ) (x y : Fin k→ℝ) : ℝ :=
  Real.exp (-T*ginibreWeylZeroEnergy k/2)*ginibreOrbitalRealIntegral y (fun j ↦ x j/T)/
    (crossoverConeWeylRatio x*crossoverConeWeylRatio y)

theorem continuous_crossoverConeRadialHeatFactor {k : ℕ} (T : ℝ) :
    Continuous (fun p : (Fin k→ℝ)×(Fin k→ℝ) ↦ crossoverConeRadialHeatFactor T p.1 p.2) := by
  have h : Continuous (fun p : (Fin k→ℝ)×(Fin k→ℝ) ↦ (p.2,fun j ↦ p.1 j/T)) :=
    continuous_snd.prodMk (continuous_pi fun j ↦ ((continuous_apply j).comp continuous_fst).div_const _)
  have hOrb := (continuous_ginibreOrbitalRealIntegral_joint k).comp h
  have hR₁ := (continuous_crossoverConeWeylRatio k).comp
    (continuous_fst : Continuous (Prod.fst : (Fin k→ℝ)×(Fin k→ℝ)→(Fin k→ℝ)))
  have hR₂ := (continuous_crossoverConeWeylRatio k).comp
    (continuous_snd : Continuous (Prod.snd : (Fin k→ℝ)×(Fin k→ℝ)→(Fin k→ℝ)))
  exact (hOrb.const_mul _).div (hR₁.mul hR₂) fun p ↦
    (mul_pos (crossoverConeWeylRatio_pos p.1) (crossoverConeWeylRatio_pos p.2)).ne'

@[simp] theorem crossoverConeRadialHeatFactor_zero (k : ℕ) (T : ℝ) :
    crossoverConeRadialHeatFactor T (0:Fin k→ℝ) 0=Real.exp (-T*ginibreWeylZeroEnergy k/2) := by
  unfold crossoverConeRadialHeatFactor
  rw [show (fun j : Fin k ↦ (0:Fin k→ℝ) j/T)=0 by funext j; simp]
  simp

private theorem det_crossoverVandermonde_div {k : ℕ} (x : Fin k→ℝ) (T : ℝ) :
    (Matrix.vandermonde fun j ↦ x j/T).det=(Matrix.vandermonde x).det/
      T^(∑ i : Fin k,(Finset.Ioi i).card) := by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  simp only [← sub_div,Finset.prod_div_distrib,Finset.prod_const,Finset.prod_pow_eq_pow_sum]

set_option maxHeartbeats 8700000 in
theorem crossoverConeWeylRadialDensity_div_denominator_sq {k : ℕ} {T : ℝ} (hT : 0<T)
    {x y : Fin k→ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    crossoverConeWeylRadialDensity T x y/(crossoverConeWeylDenominator y)^2 =
      (crossoverConeGaussianOrbitalFactor T x y/
        ((k.factorial:ℝ)*(∏ j : Fin k,(j.val.factorial:ℝ))*T^(∑ i : Fin k,(Finset.Ioi i).card)))*
      crossoverConeRadialHeatFactor T x y := by
  let a (j : Fin k) := x j/T
  let B := ∏ j : Fin k,(j.val.factorial:ℝ)
  let V (x : Fin k→ℝ) := (Matrix.vandermonde x).det
  let A := (ginibreOrbitalExpMatrix y a).det
  let O := ginibreOrbitalRealIntegral y a
  let n := ∑ i : Fin k,(Finset.Ioi i).card
  have ha : StrictMono a := fun i j hij ↦ div_lt_div_of_pos_right (hx hij) hT
  have hB : B≠0 := (Finset.prod_pos fun j _ ↦ (by positivity : 0<(j.val.factorial:ℝ))).ne'
  have hVa : V a≠0 := (ginibreVandermonde_det_pos a ha).ne'
  have hVx : V x≠0 := (ginibreVandermonde_det_pos x hx).ne'
  have hVy : V y≠0 := (ginibreVandermonde_det_pos y hy).ne'
  have hO : O=B*(A/(V y*V a)) := ginibreOrbitalRealIntegral_eq_det k y a hy ha
  have hA : A=O*(V y*V a)/B := by
    rw [hO]
    field_simp [hB,hVa,hVy]
  have hV : V a=V x/T^n := det_crossoverVandermonde_div x T
  have hR₁ := (crossoverConeWeylRatio_pos x).ne'
  have hR₂ := (crossoverConeWeylRatio_pos y).ne'
  have hN : (k.factorial:ℝ)≠0 := by positivity
  unfold crossoverConeWeylRadialDensity crossoverConeRadialHeatFactor
  rw [crossoverConeGaussianAlternant_eq_orbitalDet hT]
  change _ / (crossoverConeWeylDenominator y)^2 = _
  have he : (ginibreOrbitalExpMatrix y (fun j ↦ x j/T)).det=A := rfl
  rw [he,hA,hV,crossoverConeWeylDenominator_eq_vandermonde_mul_ratio x,
    crossoverConeWeylDenominator_eq_vandermonde_mul_ratio y]
  change (Real.exp (-T*ginibreWeylZeroEnergy k/2)/((k.factorial:ℝ)*(V x*crossoverConeWeylRatio x))) *
    (crossoverConeGaussianOrbitalFactor T x y*(O*(V y*(V x/T^n))/B)*(V y*crossoverConeWeylRatio y)) /
      (V y*crossoverConeWeylRatio y)^2 = _
  field_simp [hN,hB,hVx,hVy,hR₁,hR₂,hT.ne']
  ring

theorem tendsto_crossoverConeRadialHeatFactor_at_collision {k : ℕ} (T : ℝ)
    {x y : ℕ→Fin k→ℝ} (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverConeRadialHeatFactor T (x n) (y n)) atTop
      (𝓝 (Real.exp (-T*ginibreWeylZeroEnergy k/2))) := by
  have h := ((continuous_crossoverConeRadialHeatFactor T).tendsto
    ((0:Fin k→ℝ),(0:Fin k→ℝ))).comp (hx.prodMk_nhds hy)
  change Tendsto (fun n ↦ crossoverConeRadialHeatFactor T (x n) (y n)) atTop
    (𝓝 (crossoverConeRadialHeatFactor T (0:Fin k→ℝ) 0)) at h
  rwa [crossoverConeRadialHeatFactor_zero] at h

end NHBandPoisson
