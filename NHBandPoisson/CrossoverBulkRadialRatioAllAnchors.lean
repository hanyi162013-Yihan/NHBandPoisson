module

public import NHBandPoisson.CrossoverBulkRetainedRadialMark

/-! The microscopic radial correction is uniform in the starting
unitary when the same shrinking retained chart is used. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "V[" l "]" => J[l]×(F×F)→ℝ

set_option maxHeartbeats 3800000 in
theorem eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors_movingOffsets
    {Ω : ℕ→Type*}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : ℕ→F→ℂ) (hd : ∀ n,(Matrix.diagonal (d n)).trace=0)
    {Q : ℝ} (hQ : 0≤Q) (hNorm : ∀ n,‖Matrix.diagonal (d n)‖≤Q)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) {e : ℝ} (he : 0<e) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let A n (u : U) := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u) (Z n) (b n)
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let G n (u : U) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u) (Z n) (a n)
    let z n (j : F) := a n+(σ n:ℂ)*d n j
    ∀ᶠ n in atTop,∀ (u : U) (p : E n),p∈A n u →
      IsUnit (G n u (z n) p) ∧ IsUnit (G n u (fun _ ↦ a n) p) ∧
        ‖G n u (z n) p/G n u (fun _ ↦ a n) p-1‖<e := by
  intro σ A E G z
  let anchor (n : ℕ) (p : U×Ω n) := p.1
  let Z' (n : ℕ) (p : U×Ω n) := Z n p.2
  have h := eventually_crossoverBulkRetainedRadialCorrection_near_one_movingOffsets (k:=k) l hl hSize a hδ ha d hd hQ hNorm
    W hW hRatio anchor Z' b hb₀ hb he
  filter_upwards [h] with n hn u p hp
  let q : (J[l n]→M)×((U×Ω n)×(Fin (l n)→X)) := (p.1,((u,p.2.1),p.2.2))
  obtain ⟨hFlat,hShift,hNear⟩ := hn q (by exact hp)
  exact ⟨hShift,hFlat,hNear⟩

set_option maxHeartbeats 3800000 in
theorem eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors
    {Ω : ℕ→Type*}
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (a : ℕ→ℂ) {δ : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2)
    (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (W : ℕ→ℝ) (hW : ∀ n,0<W n) {τ : ℝ}
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (Z : ∀ n,Ω n→V[l n]) (b : ℕ→ℝ)
    (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) {e : ℝ} (he : 0<e) :
    let σ n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
    let A n (u : U) := crossoverBulkRetainedNormalizedChart (k:=k) (fun _ : Ω n ↦ u) (Z n) (b n)
    let E n := (J[l n]→M)×(Ω n×(Fin (l n)→X))
    let G n (u : U) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω n ↦ u) (Z n) (a n)
    let z n (j : F) := a n+(σ n:ℂ)*d j
    ∀ᶠ n in atTop,∀ (u : U) (p : E n),p∈A n u →
      IsUnit (G n u (z n) p) ∧ IsUnit (G n u (fun _ ↦ a n) p) ∧
        ‖G n u (z n) p/G n u (fun _ ↦ a n) p-1‖<e :=
  eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors_movingOffsets l hl hSize a hδ ha (fun _ ↦ d) (fun _ ↦ hd)
    (norm_nonneg _) (fun _ ↦ le_rfl) W hW hRatio Z b hb₀ hb he

end NHBandPoisson
