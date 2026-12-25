module

public import NHBandPoisson.CrossoverSourcePositiveUniformGram

/-! The empirical inverse square root of the Gram mean gives the same
normalized path as its continuum counterpart in the compact-uniform limit. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator Topology ComplexOrder MatrixOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Γ[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)
local notation "Y[" k "]" => C(unitInterval,M[k])

def crossoverSourceGramCongruencePath {k : ℕ} (a : M[k]) (p : Γ[k]) : Y[k] :=
  let b := (CFC.sqrt a)⁻¹
  let P : Y[k] := ⟨fun t ↦ p t,p.continuous⟩
  ContinuousMap.const unitInterval b * P * ContinuousMap.const unitInterval bᴴ

theorem continuousAt_crossoverSourceGramCongruencePath {k : ℕ}
    (x : {a : M[k] // 0 ≤ a} × Γ[k]) (hx : x.1.val.PosDef) :
    ContinuousAt (fun v : {a : M[k] // 0 ≤ a} × Γ[k] ↦ crossoverSourceGramCongruencePath v.1.val v.2) x := by
  let s (v : {a : M[k] // 0 ≤ a} × Γ[k]) := CFC.sqrt v.1.val
  have hS : Continuous s := CFC.continuousOn_sqrt.comp_continuous
    (continuous_subtype_val.comp continuous_fst) (fun v ↦ v.1.property)
  have hU : IsUnit (s x) := by
    apply isUnit_of_mul_isUnit_left (y := s x)
    simpa only [s,CFC.sqrt_mul_sqrt_self _ x.1.property] using hx.isUnit
  have hInv : ContinuousAt (fun v ↦ (s v)⁻¹) x := by
    apply (continuousAt_matrix_inv (s x) ?_).comp (f := s) hS.continuousAt
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hConst : Continuous (ContinuousMap.const unitInterval : M[k] → Y[k]) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst
  have hP : Continuous (fun p : Γ[k] ↦ (⟨fun t ↦ p t,p.continuous⟩ : Y[k])) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval
  have hConj : Continuous (fun B : M[k] ↦ Bᴴ) := continuous_id.matrix_conjTranspose
  exact ((hConst.continuousAt.comp hInv).mul (hP.continuousAt.comp continuous_snd.continuousAt)).mul
    (hConst.continuousAt.comp (hConj.continuousAt.comp hInv))

theorem crossoverSourceGramCongruencePath_posDef {k : ℕ} {a : M[k]}
    (ha : a.PosDef) (p : Γ[k]) (hp : ∀ t, (Matrix.of (p t)).PosDef) (t : unitInterval) :
    (crossoverSourceGramCongruencePath a p t).PosDef := by
  let b := CFC.sqrt a
  have hb : IsUnit b := by
    apply isUnit_of_mul_isUnit_left (y := b)
    simpa only [b,CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg] using ha.isUnit
  change (b⁻¹*(Matrix.of (p t))*b⁻¹ᴴ).PosDef
  exact (hp t).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
    (Matrix.isUnit_nonsing_inv_iff.mpr hb))

theorem crossoverSourceGramCongruencePath_closedState_at_grid {k l : ℕ}
    (u : GinibreHermitianComponent k → RingIncrements (l+1)) (i : Fin (l+1)) :
    let P := crossoverQuadraticGramPath k (crossoverClosedTangentStatePath k l u)
    crossoverSourceGramCongruencePath (crossoverSourceGridGramAverage l P) P (crossoverGridEndpoint l i.castSucc) =
      ginibreFrameSiteMass (ginibreFramePhysicalPrefix u) i := by
  intro P
  have hG := crossoverSourceGridGramAverage_closedState u
  have hP := crossoverQuadraticGramPath_closedTangentState_at_grid k l u i
  change (CFC.sqrt (crossoverSourceGridGramAverage l P))⁻¹ *
    (Matrix.of (P (crossoverGridEndpoint l i.castSucc))) * ((CFC.sqrt (crossoverSourceGridGramAverage l P))⁻¹)ᴴ = _
  rw [hG,hP]
  unfold ginibreFrameSiteMass ginibreFramePhysicalPrefix ginibreMassNormalizedFrame ginibreFrameMassRoot ginibreFrameAnchoredPrefix
  have hOf (A : M[k]) : Matrix.of A = A := by ext; rfl
  simp only [hOf,Matrix.conjTranspose_mul,Matrix.mul_assoc]

set_option maxHeartbeats 4600000 in
theorem eventually_norm_crossoverSourceGramCongruencePath_sub_le_on_compact {k : ℕ}
    (K : Set Γ[k]) (hK : IsCompact K) (hPos : ∀ p ∈ K, ∀ t, (Matrix.of (p t)).PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p ∈ K,
      ‖crossoverSourceGramCongruencePath (crossoverSourceGridGramAverage l p) p -
        crossoverSourceGramCongruencePath (crossoverSourceContinuousGramAverage p) p‖ ≤ ε := by
  let Psd := {a : M[k] // 0 ≤ a}
  let R (p : K) : Psd × Γ[k] :=
    (⟨crossoverSourceContinuousGramAverage p.val,
      (crossoverSourceContinuousGramAverage_posDef p.val (hPos p.val p.property)).posSemidef.nonneg⟩,p.val)
  have hr : Continuous R := (((continuous_crossoverSourceContinuousGramAverage k).comp
    continuous_subtype_val).subtype_mk _).prodMk continuous_subtype_val
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := range R
  have hS : IsCompact S := isCompact_range hr
  let f (x : Psd × Γ[k]) := crossoverSourceGramCongruencePath x.1.val x.2
  have hf : ∀ x ∈ S, ContinuousAt f x := by
    rintro _ ⟨p,rfl⟩
    exact continuousAt_crossoverSourceGramCongruencePath (R p)
      (crossoverSourceContinuousGramAverage_posDef p.val (hPos p.val p.property))
  obtain ⟨r,hr',hClose⟩ := Metric.mem_uniformity_dist.mp
    (hS.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity hε))
  filter_upwards [eventually_norm_crossoverSourceGridGramAverage_sub_le_on_compact K hK (half_pos hr')] with l hl p hp
  let x := R ⟨p,hp⟩
  let y : Psd × Γ[k] :=
    (⟨crossoverSourceGridGramAverage l p,(crossoverSourceGridGramAverage_posDef l p (hPos p hp)).posSemidef.nonneg⟩,p)
  have hdist : dist x y < r := by
    rw [Prod.dist_eq]
    change max (dist (crossoverSourceContinuousGramAverage p) (crossoverSourceGridGramAverage l p)) (dist p p) < r
    rw [dist_self,max_lt_iff,dist_comm,dist_eq_norm]
    exact ⟨(hl p hp).trans_lt (half_lt_self hr'),hr'⟩
  have hx : x ∈ S := mem_range_self (⟨p,hp⟩ : K)
  have h : dist (f x) (f y) < ε := (hClose hdist) hx
  rw [dist_comm,dist_eq_norm] at h
  exact h.le

def crossoverSourcePositiveStateGram {k : ℕ}
    (x : C(unitInterval,Fin k→ℝ) × Γ[k]) : Y[k] :=
  let P := crossoverQuadraticGramPath k x
  crossoverSourceGramCongruencePath (crossoverSourceContinuousGramAverage P) P

theorem continuous_crossoverSourcePositiveStateGram (k : ℕ) :
    Continuous (crossoverSourcePositiveStateGram (k := k)) := by
  let P := crossoverQuadraticGramPath k
  have hP := continuous_crossoverQuadraticGramPath k
  let A (x : C(unitInterval,Fin k→ℝ) × Γ[k]) : {a : M[k] // 0 ≤ a} × Γ[k] :=
    (⟨crossoverSourceContinuousGramAverage (P x), (crossoverSourceContinuousGramAverage_posDef (P x)
      (crossoverQuadraticGramPath_posDef k x)).posSemidef.nonneg⟩,P x)
  have hA : Continuous A := (((continuous_crossoverSourceContinuousGramAverage k).comp hP).subtype_mk _).prodMk hP
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_crossoverSourceGramCongruencePath (A x) ?_).comp (f := A) hA.continuousAt
  exact crossoverSourceContinuousGramAverage_posDef (P x) (crossoverQuadraticGramPath_posDef k x)

theorem crossoverSourcePositiveStateGram_posDef {k : ℕ}
    (x : C(unitInterval,Fin k→ℝ) × Γ[k]) (t : unitInterval) :
    (crossoverSourcePositiveStateGram x t).PosDef :=
  crossoverSourceGramCongruencePath_posDef (crossoverSourceContinuousGramAverage_posDef _
    (crossoverQuadraticGramPath_posDef k x)) _ (crossoverQuadraticGramPath_posDef k x) t

end NHBandPoisson
