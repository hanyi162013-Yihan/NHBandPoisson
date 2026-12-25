module

public import NHBandPoisson.CrossoverCompactBridgeInterpolatedPath
public import NHBandPoisson.GinibreHeatChartAngularWinding

/-! The lattice modulus controls oscillation of the interpolated
compact bridge between all pairs of sufficiently close times. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)

set_option maxHeartbeats 5700000 in
theorem dist_crossoverCompactBridgeInterpolatedPath_le_modulus {k l : ℕ}
    (x : Fin (l+1)→G[k]) (r : ℕ) (s t : unitInterval)
    (h : (l+1:ℝ)*|(t:ℝ)-(s:ℝ)|+1≤(2:ℝ)^r) :
    dist (crossoverCompactBridgeInterpolatedPath l x s) (crossoverCompactBridgeInterpolatedPath l x t)≤
      3*crossoverCompactGridModulus r x := by
  let M := crossoverCompactGridModulus r x
  let P := crossoverCompactBridgeInterpolatedPath l x
  let Z := crossoverCompactBridgeGrid l x
  let i := crossoverLatticeCell l s
  let j := crossoverLatticeCell l t
  have hAt (u v : Fin (l+2)) (huv : u≤v) (hLen : v.val-u.val≤2^r) :
      dist (Z v) (Z u)≤M := dist_crossoverCompactBridgeGrid_le x u v r huv hLen
  have hNear (u : unitInterval) : dist (P u) (Z (crossoverLatticeCell l u).castSucc)≤M := by
    let a := crossoverLatticeCell l u
    have hLen : a.succ.val-a.castSucc.val≤2^r := by
      rw [Fin.val_succ,Fin.val_castSucc,Nat.add_sub_cancel_left]
      exact Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have ha : a.castSucc≤a.succ := by
      change a.val≤a.val+1
      omega
    exact (dist_crossoverLatticeInterpolatedPath_left_le l Z u).trans (hAt _ _ ha hLen)
  have hLen (u v : unitInterval) (huv : crossoverLatticeCell l u≤crossoverLatticeCell l v)
      (hUV : (l+1:ℝ)*|(v:ℝ)-(u:ℝ)|+1≤(2:ℝ)^r) :
      (crossoverLatticeCell l v).val-(crossoverLatticeCell l u).val≤2^r := by
    have hLeft := (crossoverLatticeCell_bounds l u).2.2
    have hRight := (crossoverLatticeCell_bounds l v).2.1
    have hDiff : ((crossoverLatticeCell l v).val:ℝ)-((crossoverLatticeCell l u).val:ℝ)≤
        (l+1:ℝ)*((v:ℝ)-(u:ℝ))+1 := by nlinarith only [hLeft,hRight]
    have hAbs := mul_le_mul_of_nonneg_left (le_abs_self ((v:ℝ)-(u:ℝ))) (by positivity : 0≤(l+1:ℝ))
    have he := hDiff.trans ((add_le_add hAbs (le_refl (1:ℝ))).trans hUV)
    rw [← Nat.cast_sub huv] at he
    exact_mod_cast he
  have hMiddle : dist (Z i.castSucc) (Z j.castSucc)≤M := by
    rcases le_total i j with hIJ | hJI
    · rw [dist_comm]
      exact hAt _ _ hIJ (hLen s t hIJ h)
    · have h' : (l+1:ℝ)*|(s:ℝ)-(t:ℝ)|+1≤(2:ℝ)^r := by
        rw [abs_sub_comm]
        exact h
      exact hAt _ _ hJI (hLen t s hJI h')
  have hRight : dist (Z j.castSucc) (P t)≤M := by rw [dist_comm]; exact hNear t
  exact (dist_triangle4 (P s) (Z i.castSucc) (Z j.castSucc) (P t)).trans
    ((add_le_add (add_le_add (hNear s) hMiddle) hRight).trans_eq (by ring))

set_option maxHeartbeats 5400000 in
theorem exists_crossoverCompactBridge_interpolatedOscillation_le (k : ℕ) (hk : 0<k)
    {TMin TMax : ℝ} (hMin : 0<TMin) (hMax : TMin≤TMax) (j : ℕ) (hj : 2≤j) :
    ∃ C>0,∀ {l : ℕ} {τ : ℝ},0<τ → TMin≤(l+1:ℝ)*τ → (l+1:ℝ)*τ≤TMax →
      ∀ {d r : ℕ},l+1≤2^d → r≤d → (2:ℝ)^r*τ≤TMin/2 →
      ∀ {ε Δ : ℝ},0<ε → (l+1:ℝ)*Δ+1≤(2:ℝ)^r →
      ginibreSpectralHeatBridge k τ l
        {x : Fin (l+1)→G[k] | ∃ s t : unitInterval, |(t:ℝ)-(s:ℝ)|≤Δ ∧
          ε≤dist (crossoverCompactBridgeInterpolatedPath l x s)
            (crossoverCompactBridgeInterpolatedPath l x t)}≤
        ENNReal.ofReal (((C*((2:ℝ)^(d-r))^(1/4:ℝ))/(ε/3))^(2*j)*((2:ℝ)^r*τ)^j) := by
  obtain ⟨C,hC,H⟩ := exists_eLpNorm_crossoverCompactGridModulus_le k hk hMin hMax j hj
  refine ⟨C,hC,?_⟩
  intro l τ hτ hLo hHi d r hD hR hSmall ε Δ hε hΔ
  have hSubset : {x : Fin (l+1)→G[k] | ∃ s t : unitInterval, |(t:ℝ)-(s:ℝ)|≤Δ ∧
      ε≤dist (crossoverCompactBridgeInterpolatedPath l x s)
        (crossoverCompactBridgeInterpolatedPath l x t)}⊆
      {x | ε/3≤crossoverCompactGridModulus r x} := by
    rintro x ⟨s,t,hDist,hLarge⟩
    have hWeight : 0≤(l+1:ℝ) := by positivity
    have h : (l+1:ℝ)*|(t:ℝ)-(s:ℝ)|+1≤(2:ℝ)^r :=
      (add_le_add (mul_le_mul_of_nonneg_left hDist hWeight) (le_refl (1:ℝ))).trans hΔ
    have he := hLarge.trans (dist_crossoverCompactBridgeInterpolatedPath_le_modulus x r s t h)
    change ε/3≤crossoverCompactGridModulus r x
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by linarith only [he])
  refine (measure_mono hSubset).trans ?_
  exact ginibre_measure_ge_of_eLpNorm_two_mul_le (ginibreSpectralHeatBridge k τ l)
    (crossoverCompactGridModulus r) (crossoverCompactGridModulus_nonneg r) (by omega)
    (by positivity) (by positivity) (by positivity) (H hτ hLo hHi hD hR hSmall)

end NHBandPoisson
