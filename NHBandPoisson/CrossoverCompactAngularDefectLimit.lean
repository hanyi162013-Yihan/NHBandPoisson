module

public import NHBandPoisson.CrossoverCompactAngularDefectMass
public import NHBandPoisson.CrossoverDefectSetSum
public import NHBandPoisson.GinibreFramePinnedTangentHessian

/-! Summation over compact angular defects in pinned tangent units
at bounded aspect ratio. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k + 1))
local notation "K[" k "]" => GinibreHermitianComponent (k + 1)

noncomputable def crossoverCompactAngularTangentVolume (k n W : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))^n *
    (∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight 0 (W:ℝ) y)^Fintype.card K[k]

theorem crossoverCompactAngularTangentVolume_ne_zero_ne_top (k n W : ℕ) (hW : 0 < W) :
    crossoverCompactAngularTangentVolume k n W ≠ 0 ∧
      crossoverCompactAngularTangentVolume k n W ≠ ⊤ := by
  have hPos := posDef_ginibrePinnedTangentHessian (n := n) (q := 0) (δ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [crossoverCompactAngularTangentVolume, ← ginibreScalarTangentPartition_eq_lintegral_free,
    ginibreScalarTangentPartition_eq_pinnedDet (δ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast hW)]
  have ht : 0 < ginibreFlatCompactVolumeConstant (k+1) := Real.exp_pos _
  have hG : 0 < (Real.sqrt (ginibrePinnedTangentHessian n 0).det)⁻¹ *
      (Real.sqrt (2*Real.pi/(W:ℝ)))^n := by
    have hD := hPos.det_pos
    positivity
  exact ⟨mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr ht))
      (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hG)),
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩

set_option maxHeartbeats 8600000 in
theorem exists_crossoverCompactAngularDefectSector_le_exp (k : ℕ)
    {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    ∃ q A B β W₀ : ℝ, 0 < q ∧ 0 < A ∧ 0 < B ∧ 0 < β ∧ 1 ≤ W₀ ∧
      ∀ (n W : ℕ), 3 ≤ n+1 → W₀ ≤ (W:ℝ) → (n+1:ℝ) ≤ H*W →
      ∀ (D : Finset (Fin (n+1))), D.Nonempty →
        (∫⁻ x : Fin n → U[k], crossoverCompactClosedDefectAngularWeight D W c q x
          ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) ≤
        ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*(B*Real.exp (-β*W))^D.card) *
          crossoverCompactAngularTangentVolume k n W := by
  obtain ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,hSector⟩ :=
    exists_crossoverCompactAngularDefectSector_le k hc
  let d := Fintype.card K[k]
  let θ := ginibreFlatCompactVolumeConstant (k+1)
  let s := (min ((1:ℝ)/9) a)⁻¹
  let p := (Real.sqrt s)^(3*d)
  let T := Real.sqrt (3*Real.pi*H)^d
  let F := Real.exp (C*H)
  let β := c*q/2
  let A := (θ/C₀)*F*T
  let B := (C₀/θ)*p
  have hθ : 0 < θ := Real.exp_pos _
  have hs : 0 < s := inv_pos.mpr (lt_min (by norm_num) ha)
  have hp : 0 < p := pow_pos (Real.sqrt_pos_of_pos hs) _
  have hF : 0 < F := Real.exp_pos _
  have hT : 0 < T := by unfold T; positivity
  have hβ : 0 < β := by unfold β; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨q,A,B,β,max 1 W₀,hq,hA,hB,hβ,le_max_left _ _,?_⟩
  intro n W hL hW hWH D hD
  have hW₁ : (1:ℝ) ≤ W := (le_max_left _ _).trans hW
  have hWpos : (0:ℝ) < W := zero_lt_one.trans_le hW₁
  let e := Real.exp (-β*W)
  let b := (C₀/θ)*e
  let Z := crossoverCompactAngularTangentVolume k n W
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
  have hbEq : ENNReal.ofReal (C₀ * Real.exp (-(c/2)*(W:ℝ)*q)) * (ENNReal.ofReal θ)⁻¹ =
      ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_inv_of_pos hθ, ← ENNReal.ofReal_mul (show 0 ≤ C₀ * Real.exp (-(c/2)*(W:ℝ)*q) by positivity)]
    congr 1
    rw [show -(c/2)*(W:ℝ)*q = -β*W by unfold β; ring]
    unfold b e
    ring
  have hClose : ENNReal.ofReal (Real.exp (-c*(W:ℝ)*q)) ≤
      ENNReal.ofReal (θ/C₀) * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul (div_nonneg hθ.le hC₀.le)]
    have hCancel : θ/C₀*b = e := by
      unfold b
      field_simp [hθ.ne', hC₀.ne']
    rw [hCancel]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold β
    nlinarith [le_of_lt (mul_pos (mul_pos hc hWpos) hq)]
  have hAspect : (n+1:ℝ)/W ≤ H := (div_le_iff₀ hWpos).2 hWH
  have hExp : ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) ≤ ENNReal.ofReal F :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAspect hC.le))
  have hR : ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/W))^d ≤ ENNReal.ofReal T := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hAspect (by positivity)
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
    have := Finset.card_pos.mpr hD
    omega
  have hSector' := hSector n W hL ((le_max_right _ _).trans hW) D hD
  change _ ≤ ENNReal.ofReal (Real.exp (-c*(W:ℝ)*q)) *
    ((ENNReal.ofReal (Real.sqrt (Real.pi/(W:ℝ)))^d)⁻¹ *
      (ENNReal.ofReal (C₀*Real.exp (-(c/2)*(W:ℝ)*q)) * (ENNReal.ofReal θ)⁻¹)^(D.card-1) *
      ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) *
      ENNReal.ofReal (Real.sqrt (s^(3*D.card)))^d *
      ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/W))^d * Z) at hSector'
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
      rw [← pow_succ', hCard, ← mul_pow, ← ENNReal.ofReal_mul hb.le]
      rw [show b*p = B*Real.exp (-β*W) by unfold b B e; ring]
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ B*Real.exp (-β*W)),
        ← ENNReal.ofReal_mul (div_nonneg hθ.le hC₀.le),
        ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hθ.le hC₀.le) hF.le),
        ← ENNReal.ofReal_mul (show 0 ≤ A from hA.le),
        ← ENNReal.ofReal_mul (mul_nonneg hA.le (pow_nonneg hWpos.le _))]

theorem exists_crossoverCompactAngularDefectMass_le (k : ℕ) {H : ℝ} (hH : 0 < H) :
    ∃ q A B β W₀ : ℝ, 0 < q ∧ 0 < A ∧ 0 < B ∧ 0 < β ∧ 1 ≤ W₀ ∧
      ∀ (n W : ℕ), 3 ≤ n+1 → W₀ ≤ (W:ℝ) → (n+1:ℝ) ≤ H*W →
      crossoverCompactAngularDefectMass k n W q ≤
        ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*
          crossoverDefectSetSum (n+1) (B*Real.exp (-β*W))) *
          crossoverCompactAngularTangentVolume k n W := by
  obtain ⟨q,A,B,β,W₀,hq,hA,hB,hβ,hW₀,hSector⟩ :=
    exists_crossoverCompactAngularDefectSector_le_exp k (c := 1/18) (by norm_num) hH
  refine ⟨q,A,B,β,W₀,hq,hA,hB,hβ,hW₀,?_⟩
  intro n W hL hW hAspect
  classical
  let Γ := (Finset.univ : Finset (Fin (n+1))).powerset.erase ∅
  let X := B*Real.exp (-β*W)
  let Y := A*(W:ℝ)^Fintype.card K[k]
  let Z := crossoverCompactAngularTangentVolume k n W
  have hX : 0 ≤ X := by unfold X; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  refine (crossoverCompactAngularDefectMass_le_sum hL (c := 1/18) le_rfl q).trans ?_
  calc
    _ ≤ ∑ D ∈ Γ, ENNReal.ofReal (Y*X^D.card)*Z := by
      exact Finset.sum_le_sum fun D hD =>
        hSector n W hL hW hAspect D (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hD).1)
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hY (pow_nonneg hX _)),
        ← Finset.mul_sum]
      rfl


theorem exists_tendsto_crossoverCompactAngularDefectMass_div (k : ℕ)
    (n W : ℕ → ℕ) (hW : Tendsto W atTop atTop) {H : ℝ} (hH : 0 < H)
    (hL : ∀ᶠ j in atTop, 3 ≤ n j+1) (hAspect : ∀ᶠ j in atTop, (n j+1:ℝ) ≤ H*W j) :
    ∃ q > 0, Tendsto (fun j =>
      crossoverCompactAngularDefectMass k (n j) (W j) q /
        crossoverCompactAngularTangentVolume k (n j) (W j)) atTop (𝓝 0) := by
  obtain ⟨q,A,B,β,W₀,hq,hA,hB,hβ,hW₀,hMass⟩ :=
    exists_crossoverCompactAngularDefectMass_le k hH
  refine ⟨q,hq,?_⟩
  let d := Fintype.card K[k]
  let L (j : ℕ) := n j+1
  let w (j : ℕ) : ℝ := W j
  have hw : Tendsto w atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hAspect' : ∀ᶠ j in atTop, (L j : ℝ) ≤ H*w j := by
    simpa only [L, w, Nat.cast_add, Nat.cast_one] using hAspect
  let F (j : ℕ) := (w j)^d * crossoverDefectSetSum (L j) ((B*w j)*Real.exp (-β*w j))
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, pow_one, zero_mul, Real.exp_zero, mul_one] using
      tendsto_crossoverDefectSetSum_weighted w L hw hH.le (B := 0) (D := B) (by norm_num)
        hB.le hβ hAspect' d 1
  have hUpper : Tendsto (fun j => ENNReal.ofReal (A*F j)) atTop (𝓝 0) := by
    have hAF : Tendsto (fun j => A*F j) atTop (𝓝 (0:ℝ)) :=
      by simpa only [mul_zero] using hF.const_mul A
    have hCont := (ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.comp hAF
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hCont
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hL,hAspect,hw.eventually_ge_atTop W₀] with j hLj hAj hWj
  refine (ENNReal.div_le_of_le_mul (hMass (n j) (W j) hLj hWj hAj)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hwj : 1 ≤ w j := hW₀.trans hWj
  have hStep : B*Real.exp (-β*w j) ≤ (B*w j)*Real.exp (-β*w j) := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hwj) (Real.exp_nonneg _)
  have hSum : crossoverDefectSetSum (L j) (B*Real.exp (-β*w j)) ≤
      crossoverDefectSetSum (L j) ((B*w j)*Real.exp (-β*w j)) :=
    Finset.sum_le_sum fun D _ => pow_le_pow_left₀ (by positivity) hStep D.card
  simpa only [L, w, F, d, mul_assoc] using mul_le_mul_of_nonneg_left hSum
    (show 0 ≤ A*(w j)^d by unfold w; positivity)


end NHBandPoisson
