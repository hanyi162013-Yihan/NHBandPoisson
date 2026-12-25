module

public import NHBandPoisson.CrossoverCompactAngularCutHaar
public import NHBandPoisson.CrossoverCompactSpatialSectorSupport
public import NHBandPoisson.CrossoverSpatialRadialAngularDefectTail

/-! The microscopic spatial ordinary factor and the defect costs
are bounded by the shifted radial majorant and the cut angular
envelope, with an angular charge only on actual angular failures. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ

def crossoverSpatialRemovedAngularSteps {l : ℕ} (R A : Finset J[l]) : Finset J[l] :=
  insert (Fin.last l) (R ∪ A)

def crossoverSpatialAngularFailureThreshold {l : ℕ} (A : Finset J[l]) (q : ℝ)
    (i : J[l]) : ℝ := if i ∈ A then q else 0

theorem crossoverSpatialAngularFailureThreshold_nonneg {l : ℕ}
    (A : Finset J[l]) {q : ℝ} (hq : 0 ≤ q) (i : J[l]) :
    0 ≤ crossoverSpatialAngularFailureThreshold A q i := by
  unfold crossoverSpatialAngularFailureThreshold
  split_ifs
  · exact hq
  · exact le_rfl

theorem crossoverSpatialAngularFailureThreshold_sum {l : ℕ}
    (R A : Finset J[l]) (q : ℝ) :
    (∑ i ∈ crossoverSpatialRemovedAngularSteps R A, crossoverSpatialAngularFailureThreshold A q i) =
      q * (A.card : ℝ) := by
  have hA : A ⊆ crossoverSpatialRemovedAngularSteps R A := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_right R hi)
  simp only [crossoverSpatialAngularFailureThreshold, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem crossoverSpatialRemovedAngularSteps_card_le {l : ℕ} (R A : Finset J[l]) :
    (crossoverSpatialRemovedAngularSteps R A).card ≤ 1 + R.card + A.card := by
  have h := Finset.card_insert_le (s := R ∪ A) (a := Fin.last l)
  have h' := Finset.card_union_le R A
  unfold crossoverSpatialRemovedAngularSteps
  omega

theorem mem_crossoverCompactAngularCutSet_spatial {l k : ℕ}
    (R A : Finset J[l]) (q : ℝ) (x : J[l] → U[k])
    (hA : A = crossoverCompactAngularDefectSet q x) :
    x ∈ crossoverCompactAngularCutSet (crossoverSpatialRemovedAngularSteps R A) q
      (crossoverSpatialAngularFailureThreshold A q) := by
  classical
  have hMem (i : J[l]) : i ∈ A ↔ q ≤ ginibreAngularStepEnergy (x i) := by
    rw [hA]
    simp [crossoverCompactAngularDefectSet]
  constructor
  · intro i hi
    apply lt_of_not_ge
    intro h
    apply hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_right R ((hMem i).mpr h))
  · intro i _
    unfold crossoverSpatialAngularFailureThreshold
    split_ifs with hi
    · exact (hMem i).mp hi
    · exact ginibreAngularStepEnergy_nonneg _

set_option maxHeartbeats 4600000 in
theorem ofReal_norm_prod_ginibreRingSpatialOrdinary_with_cut_envelope {l k p : ℕ}
    (hL : 3 ≤ l+1) (W : ℕ) (z : J[l] → F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → U[k])
    {e d Q c σ r ρ q H G : ℝ}
    (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e) (hd : 0 < d) (heQ : e^2 ≤ Q)
    (hR : ∀ i, (R i).PosSemidef) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1/2) (hρ : 0 ≤ ρ) (hqρ : q ≤ ρ^2) (hq₁ : q ≤ (3/4 : ℝ)^2)
    (hc : 0 ≤ c) (hc₀ : c ≤ (d/(d+Q))^(k+1)*Real.exp (-(8*(k+1:ℝ)^2)/18)/18)
    (hσ : 0 ≤ σ) (hCost : (H*(2+r))^p ≤ Real.exp (σ*(W:ℝ)*ρ^2)) :
    let S := crossoverWishartRadiusDefectSites r R
    let T := crossoverAngularRadiusDefectSites ρ Y
    let A := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
    let D := crossoverSpatialRemovedAngularSteps S A
    let θ := crossoverSpatialAngularFailureThreshold A q
    (∀ i ∉ S, (R i - (d : ℂ) • (1 : M[k])).PosSemidef) →
    ENNReal.ofReal (‖∏ i, (ginibreRingOrdinaryRedistributedFactor (z i) R Y i)^W‖ *
      (∏ i ∈ S, (H*(1+‖R i‖))^p) * ((H*(2+r))^p)^T.card *
      Real.exp (G*∑ i, ginibreRingAngularGap Y i)) ≤
      ENNReal.ofReal ((∏ i, (R i + ((e^2 : ℝ) : ℂ) • (1 : M[k])).det.re^W) *
        Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*W*e^2))) *
      (∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H (c*(W:ℝ)*(8*(k+1:ℝ)^2)) p (R i)) *
      crossoverCompactAngularCutEnvelope D W (c-σ) q G θ (ginibreRingAngularIncrement Y) := by
  classical
  intro S T A D θ hCone
  let F := crossoverCompactDamagedPairSet D
  let X := ∏ i, (R i + ((e^2 : ℝ) : ℂ) • (1 : M[k])).det.re^W
  let E := Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*W*e^2))
  let t := c*(W:ℝ)*(8*(k+1:ℝ)^2)
  let P := ∏ i ∈ S, (H*(1+‖R i‖))^p
  let K := (H*(2+r))^p
  let C := Real.exp (G*∑ i, ginibreRingAngularGap Y i)
  have hS : S ⊆ D := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_left A hi)
  have hSF : S ⊆ F := by
    intro i hi
    exact (mem_crossoverCompactDamagedPairSet D i).mpr (Or.inr (hS hi))
  have hAD : A ⊆ D := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_union_right S hi)
  have hTF : T ⊆ F := crossoverAngularRadiusDefectSites_subset_crossoverCompactDamagedPairSet Y hρ
    (fun i hi => hAD (by
      have hθ : ρ^2 ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
        simpa [crossoverCompactAngularDefectSet] using hi
      simp [A,crossoverCompactAngularDefectSet,hqρ.trans hθ]))
  have hIntact (i : J[l]) (hi : i ∉ F) :
      ‖R i-1‖ ≤ 1/2 ∧ ‖(Y ((finRotate (l+1)).symm i)).val-(Y i).val‖ ≤ 3/4 ∧
        ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ ≤ 3/4 := by
    have hiS : i ∉ S := fun hs => hi (hSF hs)
    have hR' : ‖R i-1‖ ≤ r := by
      apply le_of_not_gt
      intro h
      apply hiS
      simp [S,crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect,h]
    obtain ⟨hPrev,hNext⟩ := angularStepEnergy_bounds_of_notMem_crossoverCompactDamagedPairSet Y q hAD hi
    exact ⟨hR'.trans hr₁,
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hPrev.le.trans hq₁),
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hNext.le.trans hq₁)⟩
  have hOrd := norm_prod_ginibreRingSpatialOrdinary_le_with_intact_angular_weight hL W z R Y S F
    hSF he hz hd heQ hR hCone hIntact hc hc₀
  have hEnv := crossoverOrdinaryIntactAngularWeight_mul_defect_le F W Y (c := c) hρ
    (show 0 ≤ K by unfold K; positivity) hσ hTF hCost
  have hX : 0 ≤ X := Finset.prod_nonneg fun i _ => pow_nonneg (Complex.nonneg_iff.mp
    ((hR i).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e,rfl⟩))).det_nonneg).1 _
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => by positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hRadial : ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H t p (R i) =
      ENNReal.ofReal ((Real.exp t)^S.card*P) :=
    prod_crossoverWishartRadiusDefectWeightWithPenalty_eq r H t hH R
  have hA : ginibreRingAngularIncrement Y ∈ crossoverCompactAngularCutSet D q θ :=
    mem_crossoverCompactAngularCutSet_spatial S A q _ rfl
  rw [crossoverCompactAngularCutEnvelope_ring hL, indicator_of_mem hA, hRadial,
    ← ENNReal.ofReal_mul (show 0 ≤ X*E by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ (X*E)*((Real.exp t)^S.card*P) by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ‖∏ i, (ginibreRingOrdinaryRedistributedFactor (z i) R Y i)^W‖ * P * K^T.card * C ≤
    (X*E)*((Real.exp t)^S.card*P)*(crossoverOrdinaryIntactAngularWeight F W (c-σ) Y*C)
  calc
    _ ≤ (X * crossoverOrdinaryIntactAngularWeight F W c Y * E * (Real.exp t)^S.card) *
        P * K^T.card * C := by gcongr
    _ = (X*E)*((Real.exp t)^S.card*P)*
        ((crossoverOrdinaryIntactAngularWeight F W c Y*K^T.card)*C) := by ring
    _ ≤ _ := by gcongr

end NHBandPoisson
