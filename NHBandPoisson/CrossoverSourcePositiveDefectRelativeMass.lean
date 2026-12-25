module

public import NHBandPoisson.CrossoverSourcePositiveDefectSectorIntegral
public import NHBandPoisson.CrossoverSourcePositiveDefectProductRelativeMass

/-! After Gaussian normalization each nonempty shifted collar sector has
the same exponentially small size as in the scalar positive chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory WithLp Filter Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "U[" k "," n "]" => (K[k]→RingIncrements (n+1))
local notation "Y[" k "," n "]" => (Fin n→HermitianMatrixCoordinates (k+1))
local notation "loss[" k "]" => (12*(48*(k+1:ℝ))^2*8^4*(Fintype.card K[k]:ℝ))

set_option maxHeartbeats 11500000 in
theorem exists_crossoverSourcePositiveTranslatedHaar_relative_envelope (k : ℕ)
    {δ H S η : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (_hS : 0≤S) (hη : 0<η) :
    ∃ (ρ : ℝ) (m : ℕ) (θ A B P b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      (∀ n (u : U[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)=∅ →
        u∈ginibreFrameClippingBox η) ∧
      ∀ᶠ W : ℝ in atTop, ∀ n : ℕ, 3≤n+1 → ((n+1:ℕ):ℝ)/W≤H →
      ∀ (a : ℂ), ‖a‖^2≤1-δ → ∀ T : ℝ, 0≤T → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ D : Finset (Fin (n+1)),
        let q := ‖a‖^2
        let Z := ginibreFrameTangentFreePartition (k+1) n q W
        let d := Fintype.card K[k]
        ∃ g : Y[k,n] → ℝ≥0∞,
          (∫⁻ y, g y) ≤ ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card)*Z ∧
          ∀ y, crossoverSourcePositiveDefectCollarSet ρ m y=D → ∀ C : M[k+1], C.trace=0 →
            (∃ t : ℝ, 0≤t ∧ ‖(a • (1:M[k+1])+C).det‖^2=t^Fintype.card (Fin (k+1)) ∧ |t-‖a‖^2|≤16*T^2) →
            crossoverSourcePositiveTranslatedHaarWeight W a C y *
              ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost (crossoverSourcePositiveHaarChartBack y) C)) ≤ g y := by
  let γ := δ/8
  have hγ : 0<γ := by unfold γ; positivity
  have hγ₁ : γ≤1 := by unfold γ; linarith only [hδ₁]
  obtain ⟨c,r,hc,hc₁,hr,hSec⟩ := exists_crossoverSourcePositiveTranslatedHaar_sector_envelope k hδ hδ₁
  obtain ⟨ε₀,C,W₀,hε₀,hC,hW₀,hRet⟩ :=
    exists_lintegral_crossoverSourcePositiveRetainedQuartic_le k hγ hγ₁ hc hc₁ (show 0≤loss[k] by positivity)
  let ε := min η (min r ε₀)
  have hε : 0<ε := lt_min hη (lt_min hr hε₀)
  have hεr : ε≤r := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀' : ε≤ε₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hεη : ε≤η := min_le_left _ _
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,hChart,hSector⟩ := hSec ε hε hεr
  obtain ⟨A,B,P,hA,hB,hP,hProduct⟩ := exists_crossoverPositiveDefectSector_product_relative_bounds
    k hγ hγ₁ hH hc hc₁ hC
  let L := 16*S*((k+1:ℝ)*(2+2*ε/3))
  refine ⟨ρ,m,θ,Real.exp L*A,B,P,b,hρ,hm,hθ,mul_pos (Real.exp_pos _) hA,hB,hP,hb,?_,?_⟩
  · intro n u h i p
    exact (hChart n u h i p).trans hεη
  filter_upwards [hProduct,eventually_ge_atTop W₀] with W hProd hWidth n hn hRatio a hBulk T hT hSmall hSize D q Z d
  have hW : 0<W := hW₀.trans_le hWidth
  have hq : 0≤q := sq_nonneg _
  have hBulkγ : q≤1-γ := by unfold q γ; linarith only [hBulk,hδ]
  let E := insert (Fin.last n) D
  let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))
  let M₁ := ∫⁻ y, crossoverSourcePositiveDefectRetainedShiftWeight (k := k) D q c ε W loss[k] y
  let R := 16*T^2*((n+1:ℝ)*(k+1:ℝ)*(2+2*ε/3))
  have hFixed (i : Fin (n+1)) : (finRotate (n+1)).symm i≠i := fun h ↦
    finRotate_ne_self hn i (by simpa only [Equiv.apply_symm_apply] using
      (congrArg (finRotate (n+1)) h).symm)
  have hG := hRet (finRotate (n+1)) hFixed hq hBulkγ hWidth hε hε₀' E (crossoverPositiveRegularEdges E)
  have hComplete := lintegral_crossoverSourcePositiveDefectRetainedShiftWeight_completed_le k n D q c ε hW
    (show 0≤loss[k] by positivity)
  dsimp only at hG hComplete
  change V^(E.card*d)*_ ≤ _ at hComplete
  rw [Nat.mul_comm E.card d,pow_mul] at hComplete
  have hBound := hProd n hn hRatio hq hBulkγ D M₁ (hComplete.trans hG)
  let F := crossoverPositiveDefectBadWeight (k:=k) D (δ/8) W
  let G := crossoverSourcePositiveDefectRetainedShiftWeight (k:=k) D q c ε W loss[k]
  let K := ENNReal.ofReal (Real.exp (W*R-b*W*D.card))
  let g (y : Y[k,n]) := K*F (crossoverPinnedPositiveDefectSplit D y).1*G (crossoverPinnedPositiveDefectSplit D y).2
  refine ⟨g,?_,fun y hy C hC hSpec ↦ hSector n a C hC hBulk hT hSpec hSmall hW.le D y hy⟩
  have hSec' := lintegral_crossoverPinnedPositiveDefectSplit_le D g K F G
    (measurable_crossoverPositiveDefectBadWeight D (δ/8) W)
    (measurable_crossoverSourcePositiveDefectRetainedShiftWeight D q c ε W loss[k]) (fun _ ↦ le_rfl)
  have hCorrection : W*R≤L := by
    have h := mul_le_mul_of_nonneg_right hSize (show 0≤16*((k+1:ℝ)*(2+2*ε/3)) by positivity)
    unfold R L
    linarith only [h]
  refine hSec'.trans ?_
  change ENNReal.ofReal (Real.exp (W*R-b*W*D.card))*_ * M₁ ≤ _
  rw [mul_assoc]
  have hExp := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (sub_le_sub_right hCorrection (b*W*D.card)))
  refine (mul_le_mul' hExp hBound).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),sub_eq_add_neg,Real.exp_add,
    show -(b*W*(D.card:ℝ)) = (D.card:ℝ)*(-b*W) by ring,Real.exp_nat_mul,mul_pow]
  congr 2
  ring

theorem exists_crossoverSourcePositiveTranslatedHaar_relative_bounds (k : ℕ)
    {δ H S η : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hH : 0<H) (_hS : 0≤S) (hη : 0<η) :
    ∃ (ρ : ℝ) (m : ℕ) (A B P b : ℝ), 0<ρ ∧ 0<m ∧ 0<A ∧ 0<B ∧ 1≤P ∧ 0<b ∧
      (∀ n (u : U[k,n]), crossoverSourcePositiveDefectCollarSet ρ m (crossoverSourcePositiveHaarChart u)=∅ →
        u∈ginibreFrameClippingBox η) ∧
      ∀ᶠ W : ℝ in atTop, ∀ n : ℕ, 3≤n+1 → ((n+1:ℕ):ℝ)/W≤H →
      ∀ (a : ℂ) (C : M[k+1]), C.trace=0 → (a • (1:M[k+1])+C).IsUpperTriangular → ‖a‖^2≤1-δ →
      ∀ T : ℝ, 0≤T → (∀ i, ‖C i i‖≤T) → 16*T^2≤δ/2 → W*(n+1:ℝ)*T^2≤S →
      ∀ D : Finset (Fin (n+1)),
        let q := ‖a‖^2
        let Z := ginibreFrameTangentFreePartition (k+1) n q W
        let d := Fintype.card K[k]
        let C₀ := {y : Y[k,n] | crossoverSourcePositiveDefectCollarSet ρ m y=D}
        (∫⁻ y, C₀.indicator (crossoverSourcePositiveTranslatedHaarWeight W a C) y) ≤
          ENNReal.ofReal (A*W^d*Real.exp (B*Real.sqrt W)*(P*Real.exp (-b*W))^D.card)*Z := by
  obtain ⟨ρ,m,θ,A,B,P,b,hρ,hm,hθ,hA,hB,hP,hb,hClip,hBound⟩ :=
    exists_crossoverSourcePositiveTranslatedHaar_relative_envelope k hδ hδ₁ hH _hS hη
  refine ⟨ρ,m,A,B,P,b,hρ,hm,hA,hB,hP,hb,hClip,?_⟩
  filter_upwards [hBound,eventually_ge_atTop (0:ℝ)] with W h hW n hn hRatio a C hC hTri hBulk T hT hDiag hSmall hSize D q Z d U
  obtain ⟨g,hg,hDom⟩ := h n hn hRatio a hBulk T hT hSmall hSize D
  refine (lintegral_mono (g:=g) ?_).trans hg
  intro y
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    have he := hDom y hy C hC (exists_crossoverSourcePositiveDeterminantalCenter_of_triangular a C hC hTri hT hDiag)
    have hc : (1:ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (W*θ*ginibreRingPhysicalSchurCost (crossoverSourcePositiveHaarChartBack y) C)) :=
      ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal (Real.one_le_exp
        (mul_nonneg (mul_nonneg hW hθ.le) (ginibreRingPhysicalSchurCost_nonneg _ _))))
    exact (le_mul_of_one_le_right zero_le hc).trans he
  · rw [indicator_of_notMem hy]
    exact zero_le

end NHBandPoisson
