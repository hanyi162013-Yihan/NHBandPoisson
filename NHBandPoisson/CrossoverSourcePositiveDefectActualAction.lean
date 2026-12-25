module

public import NHBandPoisson.CrossoverSourcePositiveDefectVolumeCorrection
public import NHBandPoisson.CrossoverSourcePositiveDeterminantalCenter

/-! The actual translated upper-triangular source satisfies the tapered
positive action bound. The bulk parameter in the retained action is the
original squared center, and the determinant normalization costs only
the number of sites times the squared diagonal displacement. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

set_option maxHeartbeats 12000000 in
theorem exists_crossoverSourcePositive_actual_tapered_action_le_of_det
    (k : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      ∀ (l : ℕ) (u : U[k+1,l]) (a : ℂ) (C : M[k+1]), C.trace=0 →
      ‖a‖^2≤1-δ →
      ∀ B : ℝ, 0≤B → (∃ q' : ℝ, 0≤q' ∧ ‖(a • (1:M[k+1])+C).det‖^2=q'^Fintype.card (Fin (k+1)) ∧ |q'-‖a‖^2|≤16*B^2) → 16*B^2≤δ/2 →
      let e := finRotate (l+1)
      let f := ginibreFrameClosedTangentField u
      let D := Finset.univ.filter fun i ↦ ρ < ‖f i‖
      let w := crossoverSourcePositiveDefectTaper e D m
      let J₀ := crossoverSourcePositiveLocalGap e (crossoverSourcePositivePhysicalUnits u)
      let q := ‖a‖^2
      (∀ i ∉ D, ∀ p, |ginibreHermitianTangentComponent (f i) p| ≤ ε) ∧
      (∑ i, if w i=1 then crossoverPositivePairAction q (f i) (f (e.symm i)) else (δ/8)*J₀ i)+
        θ*ginibreRingPhysicalSchurCost u C+b*D.card-
        (12*(48*(k+1:ℝ))^2*8^4)*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4)-
        16*B^2*((l+1:ℝ)*(k+1:ℝ)*(2+2*ε/3)) ≤
        (∑ i, ginibreFramePairAction q (f i,f (e.symm i))) +
          (ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-q*ginibreRingPhysicalSchurCost u 1) := by
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,hDefect⟩ :=
    exists_crossoverSourcePositive_physical_defect_tapered_action_le k (half_pos hδ) hε
  refine ⟨ρ,m,θ,b,hρ,hm,hθ,hb,?_⟩
  intro l u a C hC hBulk B hB hSpec hSmall e f D w J₀ q
  obtain ⟨q',hq',hDet,hErr⟩ := hSpec
  let H := crossoverSourcePositivePhysicalUnits u
  let d := (k+1:ℝ)
  let N := (l+1:ℝ)*d
  let v := crossoverSourcePositiveLocalVolume e H
  let V := ∑ i, w i*(d-v i)
  let E := (l+1:ℝ)*d*(2+2*ε/3)
  have hBulk' : q'≤1-δ/2 := by
    have h := (abs_le.mp hErr).2
    linarith only [hBulk,hSmall,h]
  have hBq : q≤1-δ/2 := by change ‖a‖^2≤1-δ/2; linarith only [hBulk,hδ]
  have ha : ‖a‖≤1 := le_of_sq_le_sq (by linarith only [hBulk,hδ,norm_nonneg a]) zero_le_one
  obtain ⟨hGood,hAct⟩ := hDefect l u a C hC q' hq' hBulk' hBq ha (by simpa only [Fintype.card_fin] using hDet)
  refine ⟨hGood,?_⟩
  have hEq (i : Fin (l+1)) : crossoverSourcePositiveScalarLocalAction e H q i =
      crossoverPositivePairAction q (f i) (f (e.symm i)) := crossoverSourcePositiveScalarLocalAction_eq_pairAction u q i
  have hCost : (∑ i, crossoverSourcePositiveSiteCost e H C i)=ginibreRingPhysicalSchurCost u C :=
    sum_crossoverSourcePositivePhysicalSiteCost u C
  have hRead := sum_crossoverSourcePositiveLocalAction_eq_closed u (a • (1:M[k+1])+C) q' q
  change (∑ i, crossoverSourcePositiveLocalAction e H (a • (1:M[k+1])+C) q' i) =
    (∑ i, ginibreFramePairAction q (f i,f (e.symm i)))+
      (ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-q*ginibreRingPhysicalSchurCost u 1)+(q-q')*N at hRead
  change (∑ i, if w i=1 then crossoverSourcePositiveScalarLocalAction e H q i else ((δ/2)/4)*J₀ i)+
    θ*(∑ i, crossoverSourcePositiveSiteCost e H C i)+b*D.card-
    (12*(48*(k+1:ℝ))^2*8^4)*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4)+(q-q')*V ≤
    ∑ i, crossoverSourcePositiveLocalAction e H (a • (1:M[k+1])+C) q' i at hAct
  simp_rw [hEq,hCost,hRead,show (δ/2)/4=δ/8 by ring] at hAct
  have hV : |V-N|≤E := abs_crossoverSourcePositive_tapered_volume_readout_le u D hm hε.le hGood
  have hErr' : |(q-q')*(V-N)| ≤ (16*B^2)*E := by
    rw [abs_mul,abs_sub_comm q q']
    exact mul_le_mul hErr hV (abs_nonneg _) (by positivity)
  have hBound := (neg_abs_le ((q-q')*(V-N))).trans' (neg_le_neg hErr')
  change (∑ i, if w i=1 then crossoverPositivePairAction q (f i) (f (e.symm i)) else (δ/8)*J₀ i)+
    θ*ginibreRingPhysicalSchurCost u C+b*D.card-
    (12*(48*(k+1:ℝ))^2*8^4)*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4)-(16*B^2)*E ≤ _
  linarith only [hAct,hBound]

theorem exists_crossoverSourcePositive_actual_tapered_action_le
    (k : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      ∀ (l : ℕ) (u : U[k+1,l]) (a : ℂ) (C : M[k+1]), C.trace=0 →
      (a • (1:M[k+1])+C).IsUpperTriangular → ‖a‖^2≤1-δ →
      ∀ B : ℝ, 0≤B → (∀ i, ‖C i i‖≤B) → 16*B^2≤δ/2 →
      let e := finRotate (l+1)
      let f := ginibreFrameClosedTangentField u
      let D := Finset.univ.filter fun i ↦ ρ < ‖f i‖
      let w := crossoverSourcePositiveDefectTaper e D m
      let J₀ := crossoverSourcePositiveLocalGap e (crossoverSourcePositivePhysicalUnits u)
      let q := ‖a‖^2
      (∀ i ∉ D, ∀ p, |ginibreHermitianTangentComponent (f i) p| ≤ ε) ∧
      (∑ i, if w i=1 then crossoverPositivePairAction q (f i) (f (e.symm i)) else (δ/8)*J₀ i)+
        θ*ginibreRingPhysicalSchurCost u C+b*D.card-
        (12*(48*(k+1:ℝ))^2*8^4)*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4)-
        16*B^2*((l+1:ℝ)*(k+1:ℝ)*(2+2*ε/3)) ≤
        (∑ i, ginibreFramePairAction q (f i,f (e.symm i))) +
          (ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-q*ginibreRingPhysicalSchurCost u 1) := by
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,h⟩ := exists_crossoverSourcePositive_actual_tapered_action_le_of_det k hδ hε
  refine ⟨ρ,m,θ,b,hρ,hm,hθ,hb,?_⟩
  intro l u a C hC hTri hBulk B hB hDiag hSmall
  exact h l u a C hC hBulk B hB (exists_crossoverSourcePositiveDeterminantalCenter_of_triangular a C hC hTri hB hDiag) hSmall

end NHBandPoisson
