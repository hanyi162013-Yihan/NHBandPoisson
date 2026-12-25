module

public import NHBandPoisson.CrossoverBulkRadialSectorEnvelope
public import NHBandPoisson.CrossoverBulkMixedWishartMajorant
public import NHBandPoisson.CrossoverBulkRadialShiftSector

/-! The rectangular majorant uses the same centered radial variables as
the special determinant, including the original polynomial evaluations
on contour-error sites. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "Node" => (F×F→Fin ((k+1)*(k+1)+1))

def crossoverBulkCenteredRectangularReadout (g d : Finset J) (ξ : J→M) (t : d→Node)
    (q e : ℝ) (S : J→M) (i : J) : M :=
  crossoverBulkMixedRadialReadout g d (fun j ↦ if j∈g then ξ j else 0) t
    (fun j ↦ if j∈g then S j else S j-e^2 • (1:M)) i + q • (1:M)

theorem crossoverBulkCenteredRectangularReadout_intact
    (g d : Finset J) (ξ : J→M) (t : d→Node) (q e : ℝ) (S : J→M) {i : J}
    (hg : i∈g) (hd : i∉d) :
    crossoverBulkCenteredRectangularReadout g d ξ t q e S i = S i+(q • (1:M)-ξ i) := by
  simp only [crossoverBulkCenteredRectangularReadout,crossoverBulkMixedRadialReadout,
    dite_eq_right hd,ite_eq_left hg]
  abel

set_option maxHeartbeats 3700000 in
theorem one_add_norm_crossoverBulkCenteredRectangularReadout_le
    (g d : Finset J) (ξ : J→M) (t : d→Node) {q e r : ℝ}
    (hq : 0≤q) (hq₁ : q≤1) (he : e^2≤1) (hr : 0≤r)
    (hξ : ∀ i∈g, ‖ξ i-q • (1:M)‖≤r/2) (S : J→M) (i : J) :
    let K := 4+(k+1:ℝ)^3+r/2
    1+‖crossoverBulkCenteredRectangularReadout g d ξ t q e S i‖ ≤ K*(1+‖S i‖) := by
  classical
  intro K
  have hK : 1≤K := by unfold K; nlinarith only [hr,pow_nonneg (by positivity : 0≤(k+1:ℝ)) 3]
  have hQ : ‖q • (1:M)‖=q := by rw [norm_smul,Real.norm_of_nonneg hq,norm_one,mul_one]
  have hE : ‖e^2 • (1:M)‖=e^2 := by rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),norm_one,mul_one]
  by_cases hd : i∈d
  · have hGrid : ‖crossoverRadialGridNode (t ⟨i,hd⟩)‖≤(k+1:ℝ)^3 := by
      have h := (l2_norm_le_ginibreRadialEntryNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_crossoverRadialGridNode_le (t ⟨i,hd⟩)) (Nat.cast_nonneg _))
      push_cast at h
      convert h using 1
      ring
    rw [crossoverBulkCenteredRectangularReadout,crossoverBulkMixedRadialReadout,dite_eq_left hd]
    have hTri := (norm_add_le (crossoverRadialGridNode (t ⟨i,hd⟩)) (q • (1:M))).trans
      (add_le_add hGrid (hQ.trans_le hq₁))
    refine (show 1+‖crossoverRadialGridNode (t ⟨i,hd⟩)+q • (1:M)‖≤K by
      unfold K; linarith only [hTri,hr]).trans ?_
    exact le_mul_of_one_le_right (zero_le_one.trans hK) (le_add_of_nonneg_right (norm_nonneg _))
  · by_cases hg : i∈g
    · rw [crossoverBulkCenteredRectangularReadout_intact g d ξ t q e S hg hd]
      have hTri := norm_add_le (S i) (q • (1:M)-ξ i)
      rw [norm_sub_rev] at hTri
      have H := hTri.trans (add_le_add le_rfl (hξ i hg))
      have h₁ : 1+r/2≤K := by unfold K; nlinarith only [pow_nonneg (by positivity : 0≤(k+1:ℝ)) 3]
      have h₂ := le_mul_of_one_le_left (norm_nonneg (S i)) hK
      rw [mul_add,mul_one]
      linarith only [H,h₁,h₂]
    · simp only [crossoverBulkCenteredRectangularReadout,crossoverBulkMixedRadialReadout,
        dite_eq_right hd,ite_eq_right hg]
      have H := (norm_add_le (S i-e^2 • (1:M)) (q • (1:M))).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (hE.trans_le he))) (hQ.trans_le hq₁))
      have h₁ : 3≤K := by unfold K; nlinarith only [hr,pow_nonneg (by positivity : 0≤(k+1:ℝ)) 3]
      have h₂ := le_mul_of_one_le_left (norm_nonneg (S i)) hK
      rw [mul_add,mul_one]
      linarith only [H,h₁,h₂]

set_option maxHeartbeats 4800000 in
theorem lintegral_crossoverBulkCenteredRectangularRadialSector_le
    (μ : Measure (J→M)) (g d E : Finset J) (ξ : J→M) (t : d→Node)
    {q e r c A B : ℝ} (hq : 0≤q) (hq₁ : q≤1) (he : e^2≤1) (hr : 0≤r)
    (hc : 0≤c) (hA : 0≤A) (hB : 0≤B)
    (hξ : ∀ i∈g, ‖ξ i-q • (1:M)‖≤r/2) (n p : ℕ) :
    let a := Finset.univ \ g
    let b := (a∪d)∪E
    let v := Finset.univ \ b
    let η (i : J) := q • (1:M)-ξ i
    let Z := A*((∑ i∈v,|(η i).trace.re|)+((3/2:ℝ)*(k+1:ℝ)*r)*(b.card:ℝ)) +
      B*(2*(∑ i∈v,‖η i‖^2)+3*(b.card:ℝ))
    let K := (4+(k+1:ℝ)^3+r/2)*(2+r/2)
    let S₀ := {S : J→M | crossoverWishartRadiusDefectSites (r/2) S=E}
    let R := crossoverBulkCenteredRectangularReadout g d ξ t q e
    (∫⁻ S in S₀,
        (∏ i∈a,crossoverBulkDamagedRadialPenalty n (r/2) c (S i)) *
        ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R S))|+
          B*ginibreWishartFieldClippedOperatorEnergy (R S))) *
        ENNReal.ofReal (∏ i∈crossoverWishartRadiusDefectSites r (R S),(1+‖R S i‖)^p) ∂μ) ≤
    ENNReal.ofReal (Real.exp Z * K^(p*b.card)) *
      ∫⁻ S, ENNReal.ofReal (Real.exp (
          A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip (r/2) S)|+
          (2*B)*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip (r/2) S))) *
        ∏ i∈E,crossoverBulkWishartTailMark n p (r/2) c (S i) ∂μ := by
  classical
  intro a b v η Z K S₀ R
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_crossoverWishartRadiusDefectSector (r/2) E) ?_).trans
    (setLIntegral_le_lintegral _ _)
  intro S hS
  have hD (i : J) (hi : i∉a∪d) : i∈g ∧ i∉d := by simpa [a] using hi
  let K₀ := 4+(k+1:ℝ)^3+r/2
  have hK₀ : 1≤K₀ := by unfold K₀; nlinarith only [hr,pow_nonneg (by positivity : 0≤(k+1:ℝ)) 3]
  obtain ⟨_,hEnergy,hTrace,hPoly⟩ := crossoverBulkRadialSectorEnvelope (Nat.succ_pos k)
    (R S) S η (a∪d) hr hK₀ p
      (fun i hi ↦ by simpa only [η,norm_sub_rev] using hξ i (hD i hi).1)
      (fun i hi ↦ crossoverBulkCenteredRectangularReadout_intact g d ξ t q e S
        (hD i hi).1 (hD i hi).2)
      (one_add_norm_crossoverBulkCenteredRectangularReadout_le g d ξ t hq hq₁ he hr hξ S)
  change crossoverWishartRadiusDefectSites (r/2) S=E at hS
  rw [hS] at hEnergy hTrace hPoly
  let f := A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip (r/2) S)|+
    (2*B)*ginibreWishartFieldClippedOperatorEnergy (crossoverWishartRadiusClip (r/2) S)
  let y := A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R S))|+
    B*ginibreWishartFieldClippedOperatorEnergy (R S)
  have hY : y≤Z+f := by
    have h₁ := mul_le_mul_of_nonneg_left hEnergy hB
    have h₂ := mul_le_mul_of_nonneg_left hTrace hA
    unfold y Z f
    simp only [Nat.cast_succ] at h₂
    linarith only [h₁,h₂]
  let P := ENNReal.ofReal (K^(p*b.card))
  let Q := ∏ i∈E,ENNReal.ofReal ((1+‖S i‖)^p)
  let N := ∏ i∈a,crossoverBulkDamagedRadialPenalty n (r/2) c (S i)
  have hP : ENNReal.ofReal (∏ i∈crossoverWishartRadiusDefectSites r (R S),(1+‖R S i‖)^p)≤P*Q := by
    unfold P Q
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
      ← ENNReal.ofReal_mul (by unfold K; positivity)]
    exact ENNReal.ofReal_le_ofReal hPoly
  have hN : N*Q≤∏ i∈E,crossoverBulkWishartTailMark n p (r/2) c (S i) :=
    crossoverBulkDamagedRadialPenalty_mul_prod_le_sector n p hc a E S hS
  change N*ENNReal.ofReal (Real.exp y)*_ ≤ ENNReal.ofReal (Real.exp Z*K^(p*b.card))*
    (ENNReal.ofReal (Real.exp f)*_)
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    _ ≤ N*ENNReal.ofReal (Real.exp (Z+f))*(P*Q) :=
      mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hY))) hP
    _ = ENNReal.ofReal (Real.exp Z)*P*(ENNReal.ofReal (Real.exp f)*(N*Q)) := by
      rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hN)

set_option maxHeartbeats 4400000 in
theorem exists_lintegral_crossoverBulkCenteredRectangularRadialSector_le
    (p : ℕ) {r A B H : ℝ} (hr : 0<r) (hA : 0≤A) (hB : 0≤B) :
    ∃ W₀ : ℕ, ∃ C T β : ℝ, 0<C ∧ 0<T ∧ 0<β ∧
      ∀ {l n W : ℕ}, W₀≤W → n≤W → (l+1:ℝ)/W≤H →
      ∀ (g d E : Finset (Fin (l+1))) (ξ : Fin (l+1)→M) (t : d→Node) (q e c : ℝ),
      0≤q → q≤1 → e^2≤1 → 0≤c → c*(8*(k+1:ℝ)^2)≤β →
      (∀ i∈g, ‖ξ i-q • (1:M)‖≤r/2) →
      let a := Finset.univ \ g
      let b := (a∪d)∪E
      let v := Finset.univ \ b
      let η (i : Fin (l+1)) := q • (1:M)-ξ i
      let Z := A*((∑ i∈v,|(η i).trace.re|)+((3/2:ℝ)*(k+1:ℝ)*r)*(b.card:ℝ)) +
        B*(2*(∑ i∈v,‖η i‖^2)+3*(b.card:ℝ))
      let K := (4+(k+1:ℝ)^3+r/2)*(2+r/2)
      let R := crossoverBulkCenteredRectangularReadout g d ξ t q e
      let μ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
      (∫⁻ S in {S : Fin (l+1)→M | crossoverWishartRadiusDefectSites (r/2) S=E},
          (∏ i∈a,crossoverBulkDamagedRadialPenalty n (r/2) c (S i)) *
          ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R S))|+
            B*ginibreWishartFieldClippedOperatorEnergy (R S))) *
          ENNReal.ofReal (∏ i∈crossoverWishartRadiusDefectSites r (R S),(1+‖R S i‖)^p) ∂μ) ≤
        ENNReal.ofReal (C * Real.exp Z * K^(p*b.card) * (T*Real.exp (-β*W))^E.card) := by
  obtain ⟨W₀,C,T,β,hC,hT,hβ,HWish⟩ := exists_lintegral_crossoverBulkWishartWeightedSector_le
    (Nat.succ_pos k) p (H:=H) (half_pos hr) hA (show 0≤2*B by positivity)
  refine ⟨W₀,C,T,β,hC,hT,hβ,?_⟩
  intro l n W hW hn hAspect g d E ξ t q e c hq hq₁ he hc hcβ hξ a b v η Z K R μ
  have hw := HWish hW hn hAspect c hc (by simpa only [Nat.cast_succ] using hcβ) E
  refine (lintegral_crossoverBulkCenteredRectangularRadialSector_le μ g d E ξ t hq hq₁ he
    hr.le hc hA hB hξ n p).trans ((mul_le_mul' le_rfl hw).trans ?_)
  rw [← ENNReal.ofReal_pow (show 0≤T*Real.exp (-β*W) by positivity),
    ← ENNReal.ofReal_mul hC.le,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

end NHBandPoisson
