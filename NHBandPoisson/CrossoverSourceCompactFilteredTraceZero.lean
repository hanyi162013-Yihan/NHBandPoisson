module

public import NHBandPoisson.CrossoverSourceCompactFilteredEquivariance
public import NHBandPoisson.CrossoverSourceCompactEquivariantTraceZero

/-! Every retained finite inverse-filter quadratic converges to zero
against a traceless source, including its moving terminal conjugator. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 4500000 in
theorem tendsto_measureReal_norm_crossoverSourceCompactFilteredTraceZero_gt
    (k K : ℕ) {T : ℝ} (hT : 0 < T) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (a b : ℕ → ℝ) (ha : ∀ᶠ j in atTop, |a j| ≤ 1) (hb : ∀ᶠ j in atTop, |b j| ≤ 2)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) (hHerm : ∀ v, (ζ v).IsHermitian)
    (hConj : ∀ u v, ζ (u * v * u⁻¹) = u.val * ζ v * u.valᴴ)
    {C : ℝ} (hC : 0 ≤ C)
    (hMom : open scoped Matrix.Norms.Operator in ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 4 η ∧ eLpNorm ζ 4 η ≤ ENNReal.ofReal (C * Real.sqrt t))
    (u : ∀ j, (Fin (l j + 1) → G[k]) → C(unitInterval, M[k]))
    (s : ∀ j, Fin (l j + 1) → unitInterval)
    (hu : ∀ j x i, IsUnit (u j x (s j i)))
    (hPath : ∀ q > 0, ∃ B : Set C(unitInterval, M[k]), IsCompact B ∧
      (∀ v ∈ B, ∀ y, IsUnit (v y)) ∧ ∀ᶠ j in atTop,
        (ginibreSpectralHeatBridge k (t j) (l j)).real {x | u j x ∉ B} ≤ q)
    (D : M[k]) (hD : D.trace = 0) :
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let p (j : ℕ) : Fin (l j + 1) → Fin (l j + 1) := (finRotate (l j + 1)).symm
    let Z j (x : Fin (l j + 1) → G[k]) := crossoverCompactStandardizedLog ζ (t j) ∘ x
    let Y j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :=
      b j • ginibreCyclicGeometricSum (p j) (a j) K (Z j x) i
    let S j (x : Fin (l j + 1) → G[k]) := ∑ i,
      u j x (s j i) * (t j • Matrix.of (crossoverSourceCompactAdjacentScore k (Y j x (p j i), Y j x i))) *
        (u j x (s j i))⁻¹
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < ‖(D * S j x).trace‖}) atTop (𝓝 0) := by
  intro ν p Z Y S
  let F j (x : Fin (K + 1) → G[k]) := Matrix.of (crossoverSourceCompactFilteredBlockScore k K (a j) (b j)
    (crossoverCompactStandardizedLog ζ (t j) ∘ x))
  let w (j : ℕ) (i : Fin (l j + 1)) := if h : K + 1 ≤ l j + 1 then
    s j (ginibreCyclicWindowIndex h i (Fin.last K)) else s j i
  have hw (j : ℕ) (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) : IsUnit (u j x (w j i)) := by
    unfold w
    split_ifs <;> exact hu _ _ _
  obtain ⟨B, _, hB⟩ := exists_eventually_memLp_crossoverSourceCompactFilteredBlockScore
    k K t ht ht₀ a b ha hb ζ hζ hC hMom
  have hEq (j : ℕ) (v : G[k]) (x : Fin (K + 1) → G[k]) :
      F j (fun i ↦ v * x i * v⁻¹) = v.val * F j x * v.valᴴ :=
    crossoverSourceCompactFilteredFreeBlock_conj (ht j) (a j) (b j) ζ hHerm hConj v x
  have hF (j : ℕ) : Measurable (F j) := measurable_crossoverSourceCompactFilteredFreeBlock (t j) (a j) (b j) ζ hζ
  intro ε hε
  have h := tendsto_measureReal_norm_crossoverSourceCompactEquivariantTraceZero_gt
    k K hT l hl t ht ht₀ hTime F hF hEq u w hw hPath D hD hB ε hε
  refine h.congr' ?_
  filter_upwards [hl.eventually_ge_atTop K] with j hj
  have hN : K + 1 ≤ l j + 1 := by omega
  let e : Fin (l j + 1) ≃ Fin (l j + 1) := Equiv.ofBijective
    (fun i ↦ ginibreCyclicWindowIndex hN i (Fin.last K)) (crossoverSourceCompactFilteredBlock_terminal_bijective hN)
  congr 1
  ext x
  have hRead (i : Fin (l j + 1)) :
      F j (x ∘ ginibreCyclicWindowIndex hN i) =
        Matrix.of (crossoverSourceCompactAdjacentScore k (Y j x (p j (e i)), Y j x (e i))) := by
    unfold F crossoverSourceCompactFilteredBlockScore
    have hp := crossoverSourceCompactFilteredBlockPair_eq hN (a j) (b j) (Z j x) i
    change crossoverSourceCompactFilteredBlockPair K (a j) (b j)
      ((Z j x) ∘ ginibreCyclicWindowIndex hN i) = (Y j x (p j (e i)), Y j x (e i)) at hp
    rw [show (crossoverCompactStandardizedLog ζ (t j) ∘ (x ∘ ginibreCyclicWindowIndex hN i)) =
      (Z j x ∘ ginibreCyclicWindowIndex hN i) by rfl, hp]
  have hSum :
      (∑ i, u j x (w j i) * (if h : K + 1 ≤ l j + 1 then
          t j • F j (x ∘ ginibreCyclicWindowIndex h i) else 0) * (u j x (w j i))⁻¹) = S j x := by
    simp only [dite_eq_left hN, hRead]
    let f (i : Fin (l j + 1)) := u j x (s j i) *
      (t j • Matrix.of (crossoverSourceCompactAdjacentScore k (Y j x (p j i), Y j x i))) *
        (u j x (s j i))⁻¹
    have hwEq (i : Fin (l j + 1)) : w j i = s j (e i) := by simp only [w, dite_eq_left hN]; rfl
    simp only [hwEq]
    change (∑ i, f (e i)) = ∑ i, f i
    exact Equiv.sum_comp e f
  simp only [Set.mem_ofPred_eq, hSum]

end NHBandPoisson
