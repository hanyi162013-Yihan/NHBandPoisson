module

public import NHBandPoisson.CrossoverFrameWickFilteredOpenGridProduct
public import NHBandPoisson.CrossoverDriverCubicWickGaussianLimit

/-! The scaled Wick score and physical free path grid are observations
of the same unrestricted frame on the original recursive driver law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "F[" k "," L "]" => Fin L → HermitianMatrixCoordinates (k+1)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n (k+1)
local notation "G[" k "," r "]" => Fin (r+1) → K[k] → ℝ

def crossoverFreeFrameOpenGrid {k l r : ℕ} (s : ℝ) (t : Fin (r+1) → unitInterval)
    (y : F[k,l+1]) : G[k,r] := fun j a ↦
  quadraticOpenInterpolatedPath l s (WithLp.toLp 2 (fun i ↦ ginibreHermitianTangentComponent (y i) a)) (t j)

theorem measurable_crossoverFreeFrameOpenGrid {k l r : ℕ} (s : ℝ) (t : Fin (r+1) → unitInterval) :
    Measurable (crossoverFreeFrameOpenGrid (k := k) (l := l) s t) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro a
  apply (continuous_eval_const (t j)).measurable.comp ((quadraticOpenInterpolatedPath l s).continuous.measurable.comp _)
  apply (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr _)
  intro i
  exact (ginibreHermitianTangentComponentLinear a).toContinuousLinearMap.continuous.measurable.comp (measurable_pi_apply i)

theorem crossoverFreeFrameOpenGrid_input_smul {k l r : ℕ} (s c : ℝ) (t : Fin (r+1) → unitInterval)
    (y : F[k,l+1]) :
    crossoverFreeFrameOpenGrid s t (c • y) = crossoverFreeFrameOpenGrid (s*c) t y := by
  funext j a
  have h : (fun i : Fin (l+1) ↦ ginibreHermitianTangentComponent ((c • y) i) a) =
      c • (fun i : Fin (l+1) ↦ ginibreHermitianTangentComponent (y i) a) := by
    funext i
    exact (ginibreHermitianTangentComponentLinear a).map_smul c (y i)
  unfold crossoverFreeFrameOpenGrid
  rw [h, WithLp.toLp_smul, quadraticOpenInterpolatedPath_map_const_mul]

theorem crossoverFreeFrameOpenGrid_scale {k l r : ℕ} (s c : ℝ) (t : Fin (r+1) → unitInterval)
    (y : F[k,l+1]) :
    c • crossoverFreeFrameOpenGrid s t y = crossoverFreeFrameOpenGrid (c*s) t y := by
  funext j a
  rw [mul_comm c s, ← crossoverFreeFrameOpenGrid_input_smul s c t y]
  change c * (crossoverFreeFrameOpenGrid s t y j a) = crossoverFreeFrameOpenGrid s t (c • y) j a
  unfold crossoverFreeFrameOpenGrid
  simp only [quadraticOpenInterpolatedPath_apply]
  have h (i : Fin (l+1)) : ginibreHermitianTangentComponent ((c • y) i) a =
      c * ginibreHermitianTangentComponent (y i) a :=
    (ginibreHermitianTangentComponentLinear a).map_smul c (y i)
  simp only [h, mul_assoc, ← Finset.mul_sum]
  ring

def crossoverDriverWickActionWithFreeOpenGrid {n k r : ℕ}
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (q W : ℝ) (t : Fin (r+1) → unitInterval)
    (p : P[n,k]) : ℝ × G[k,r] :=
  let y := crossoverStandardizedFreeDriverFrame K (Real.sqrt W) p
  let x := (crossoverHierarchicalFrameDriverReadout K (k+1) p).2
  ((Real.sqrt W)⁻¹ * (crossoverFrameCubicWickScore q (crossoverCubicAdjacentCovariance q (n+1)) y).re,
   crossoverFreeFrameOpenGrid 1 t x)

set_option maxHeartbeats 8200000 in
theorem map_crossoverDriverWickActionWithFreeOpenGrid {n k r : ℕ} {q W δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (hn : 1≤n)
    (t : Fin (r+1) → unitInterval) :
    (crossoverHierarchicalFrameDriverLaw n q W (k+1)).map
      (crossoverDriverWickActionWithFreeOpenGrid (ginibreCyclicComplexRowCovariance n q W) q W t) =
    (Measure.pi (fun _ : Fin (n+1) × K[k] ↦ gaussianReal 0 1)).map
      (crossoverFrameWickActionWithOpenGrid q W t) := by
  let L := n+1
  let K := ginibreCyclicComplexRowCovariance n q W
  let s := Real.sqrt W
  let w := crossoverScalarARWeight q L
  let v := crossoverCubicAdjacentCovariance q L
  let R := crossoverStandardizedFreeDriverFrame (k := k) K s
  let y := crossoverFilteredFrameField (k := k) (L := L) (Finset.range L) w
  let g (x : F[k,L]) := (s⁻¹*(crossoverFrameCubicWickScore q v x).re, crossoverFreeFrameOpenGrid s⁻¹ t x)
  let μ := crossoverHierarchicalFrameDriverLaw n q W (k+1)
  let ν := Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)
  have hR : Measurable R := measurable_crossoverStandardizedFreeDriverFrame _ _
  have hy : Measurable y := (measurable_crossoverFrameFromGaussianComponents (k+1) L).comp
    (measurable_crossoverFilteredCoordinateFamily (Finset.range L) w)
  have hg : Measurable g :=
    ((Complex.continuous_re.measurable.comp (measurable_crossoverFrameCubicWickScore q v)).const_mul _).prodMk
      (measurable_crossoverFreeFrameOpenGrid _ _)
  have hs₀ : s ≠ 0 := (Real.sqrt_pos.mpr hW).ne'
  have hComp : crossoverDriverWickActionWithFreeOpenGrid (k := k) K q W t = g ∘ R := by
    funext p
    apply Prod.ext
    · rfl
    · let x := (crossoverHierarchicalFrameDriverReadout K (k+1) p).2
      change crossoverFreeFrameOpenGrid 1 t x = crossoverFreeFrameOpenGrid s⁻¹ t (s • x)
      rw [crossoverFreeFrameOpenGrid_input_smul, inv_mul_cancel₀ hs₀]
  rw [hComp, ← Measure.map_map hg hR,
    map_crossoverStandardizedFreeDriverFrame_eq_fullFilter hq hδ hδ' hBulk hW hn, Measure.map_map hg hy]
  congr 1
  funext x
  have hL₀ : Real.sqrt (L:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hScale : Real.sqrt ((L:ℝ)/W)*(Real.sqrt (L:ℝ))⁻¹ = s⁻¹ := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hL₀, one_mul]
  apply Prod.ext
  · change s⁻¹*(crossoverFrameCubicWickScore q v (y x)).re =
      Real.sqrt ((L:ℝ)/W)*((Real.sqrt (L:ℝ))⁻¹ * crossoverFrameInnovationWickSumOn q (Finset.range L) w Finset.univ x)
    rw [re_crossoverFrameCubicWickScore_eq_innovation_sum hq hδ hδ' hBulk hn, ← mul_assoc, hScale]
  · have h : crossoverChannelFilteredOpenGrid n q t x =
        crossoverFreeFrameOpenGrid (Real.sqrt (L:ℝ))⁻¹ t (y x) := by
      funext j a
      unfold crossoverChannelFilteredOpenGrid crossoverFreeFrameOpenGrid crossoverIidGaussianOpenPathSample y crossoverFilteredFrameField
      simp_rw [ginibreHermitianTangentComponent_ofComponents, crossoverFilteredCoordinate]
      rfl
    change crossoverFreeFrameOpenGrid s⁻¹ t (y x) =
      Real.sqrt ((L:ℝ)/W) • crossoverChannelFilteredOpenGrid n q t x
    rw [h, crossoverFreeFrameOpenGrid_scale, hScale]

end NHBandPoisson
