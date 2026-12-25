module

public import NHBandPoisson.CrossoverBulkAngularCutRotation
public import NHBandPoisson.CrossoverBulkAngularTangentNormalization

/-! The bulk angular defect sectors have exponentially small relative mass
with respect to the same Gaussian normalization as the heat limit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

set_option maxHeartbeats 9200000 in
theorem exists_crossoverBulkAngularCutSector_relative_le (k : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hG : 0≤G) (hH : 0<H) :
    ∃ q A B W₀ : ℝ, 0<q ∧ 0<A ∧ 0<B ∧ 1≤W₀ ∧
      ∀ (n W : ℕ) (q₀ : ℝ),0≤q₀ → q₀≤1-δ → 3≤n+1 → W₀≤(W:ℝ) → (n+1:ℝ)≤H*W →
      ∀ (D : Finset (J[n])),D.Nonempty → ∀ q' : ℝ,0<q' → q'≤q →
      (∫⁻ x : Fin n→U[k],
        crossoverBulkClosedAngularCutWeight D W q₀ c q' G (fun _ ↦ q') x
          ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*(B*Real.exp (-(c*q'/4)*(W:ℝ)))^D.card) *
        ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ)) := by
  obtain ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,hSector⟩ :=
    exists_crossoverBulkAngularCutSectorIntegral_le k hδ hδ₁ hc (half_pos hc) hG
  let d := Fintype.card K[k]
  let θ := ginibreFlatCompactVolumeConstant (k+1)
  let s := (min (δ/9) a)⁻¹
  let p := (Real.sqrt s)^(3*d)
  let T := Real.sqrt (3*Real.pi*(H/δ))^d
  let F := Real.exp (C*H)
  let A := (θ/C₀)*F*T
  let B := (C₀/θ)*p
  have hθ : 0 < θ := Real.exp_pos _
  have hs : 0 < s := inv_pos.mpr (lt_min (by positivity) ha)
  have hp : 0 < p := pow_pos (Real.sqrt_pos_of_pos hs) _
  have hF : 0 < F := Real.exp_pos _
  have hT : 0 < T := by unfold T; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let w₀ := max 1 (max W₀ (4*G/c))
  refine ⟨q,A,B,w₀,hq,hA,hB,le_max_left _ _,?_⟩
  intro n W q₀ hq₀ hBulk hL hW hWH D hD q' hq' hq'q
  classical
  obtain ⟨j,hj⟩ := hD
  let β := c*q'/4
  have hW₁ : (1:ℝ) ≤ W := (le_max_left _ _ : (1:ℝ)≤w₀).trans hW
  have hW₀' : W₀≤(W:ℝ) := ((le_max_left W₀ (4*G/c)).trans (le_max_right 1 _)).trans hW
  have hRate : (c/2)*(W:ℝ)+2*G≤c*W := by
    have h : 4*G/c≤(W:ℝ) := ((le_max_right W₀ (4*G/c)).trans (le_max_right 1 _)).trans hW
    have h' := (div_le_iff₀ hc).mp h
    linarith only [h']
  have hWpos : (0:ℝ) < W := zero_lt_one.trans_le hW₁
  let e := Real.exp (-β*W)
  let b := (C₀/θ)*e
  let Z := ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) n q₀ (W:ℝ))
  have he : 0 < e := Real.exp_pos _
  have hb : 0 < b := by unfold b; positivity
  have hV : (ENNReal.ofReal (Real.sqrt (Real.pi/(W:ℝ)))^d)⁻¹ ≤
      ENNReal.ofReal ((W:ℝ)^d) := by
    have hr : 0 < Real.sqrt (Real.pi/(W:ℝ)) := by positivity
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_inv_of_pos (pow_pos hr d), ← inv_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (inv_nonneg.mpr hr.le)
    rw [← Real.sqrt_inv, inv_div, Real.sqrt_le_left hWpos.le]
    have hwpi : (W:ℝ)/Real.pi ≤ W :=
      div_le_self hWpos.le (by linarith [Real.pi_gt_three])
    exact hwpi.trans (by nlinarith [mul_nonneg hWpos.le (sub_nonneg.mpr hW₁)])
  have hbEq : ENNReal.ofReal (C₀ * Real.exp (-((c/2)/2)*(W:ℝ)*q')) * (ENNReal.ofReal θ)⁻¹ =
      ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_inv_of_pos hθ, ← ENNReal.ofReal_mul (show 0 ≤ C₀ * Real.exp (-((c/2)/2)*(W:ℝ)*q') by positivity)]
    congr 1
    rw [show -((c/2)/2)*(W:ℝ)*q' = -β*W by unfold β; ring]
    unfold b e
    ring
  have hClose : ENNReal.ofReal (Real.exp (-(c/2*(W:ℝ))*q')) ≤
      ENNReal.ofReal (θ/C₀) * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul (div_nonneg hθ.le hC₀.le)]
    have hCancel : θ/C₀*b = e := by
      unfold b
      field_simp [hθ.ne', hC₀.ne']
    rw [hCancel]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold β
    nlinarith [le_of_lt (mul_pos (mul_pos hc hWpos) hq')]
  have hAspect : (n+1:ℝ)/W ≤ H := (div_le_iff₀ hWpos).2 hWH
  have hExp : ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) ≤ ENNReal.ofReal F :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAspect hC.le))
  have hR : ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/(W*(1-q₀))))^d ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    have hGap : δ≤1-q₀ := by linarith
    have hGap' : 0<1-q₀ := hδ.trans_le hGap
    rw [show 3*Real.pi*(n+1:ℝ)/(W*(1-q₀))=3*Real.pi*(((n+1:ℝ)/W)/(1-q₀)) by
      rw [_root_.div_div,mul_div_assoc]]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hAspect hGap'.le).trans
        (div_le_div_of_nonneg_left hH.le hδ hGap)) (by positivity)
  have hSqrtPow (m : ℕ) : Real.sqrt (s^m) = (Real.sqrt s)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hs.le _), ih, pow_succ]
  have hP : ENNReal.ofReal (Real.sqrt (s^(3*D.card)))^d = (ENNReal.ofReal p)^D.card := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow hp.le, hSqrtPow]
    congr 1
    unfold p
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hCard : D.card-1+1 = D.card := by
    have := Finset.card_pos.mpr ⟨j,hj⟩
    omega
  have hSector' := hSector n W q₀ hq₀ hBulk hL hW₀' hRate D j hj q' hq'q (fun _ ↦ q')
  dsimp only at hSector'
  rw [Finset.prod_const,Finset.card_erase_of_mem hj,
    crossoverBulkAngularTangentVolume_eq_gaussianVolume k n W hδ hδ₁ hq₀ hBulk
      (Nat.cast_pos.mp hWpos)] at hSector'
  rw [hbEq, hP] at hSector'
  refine hSector'.trans ?_
  calc
    _ ≤ (ENNReal.ofReal (θ/C₀)*ENNReal.ofReal b) *
        (ENNReal.ofReal ((W:ℝ)^d) * (ENNReal.ofReal b)^(D.card-1) *
          ENNReal.ofReal F * (ENNReal.ofReal p)^D.card * ENNReal.ofReal T * Z) := by
      gcongr
    _ = ENNReal.ofReal (θ/C₀) * ENNReal.ofReal F * ENNReal.ofReal T *
        ENNReal.ofReal ((W:ℝ)^d) *
          ((ENNReal.ofReal b)*(ENNReal.ofReal b)^(D.card-1) * (ENNReal.ofReal p)^D.card) * Z := by
      ac_rfl
    _ = _ := by
      change _ = ENNReal.ofReal (A*(W:ℝ)^d*(B*e)^D.card)*Z
      rw [← pow_succ', hCard, ← mul_pow, ← ENNReal.ofReal_mul hb.le]
      rw [show b*p = B*Real.exp (-β*W) by unfold b B e; ring]
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ B*Real.exp (-β*W)),
        ← ENNReal.ofReal_mul (div_nonneg hθ.le hC₀.le),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hθ.le hC₀.le) hF.le),
        ← ENNReal.ofReal_mul (show 0 ≤ A from hA.le),
        ← ENNReal.ofReal_mul (mul_nonneg hA.le (pow_nonneg hWpos.le _))]

end NHBandPoisson
