module

public import NHBandPoisson.CrossoverCompactAngularCutHaar
public import NHBandPoisson.CrossoverCompactAngularDefectLimit

/-! A fixed angular energy insertion has the same tangent volume.
The exponential defect charge is the sum of the individual cutoffs. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

set_option maxHeartbeats 7500000 in
theorem exists_crossoverCompactAngularCutEnvelope_height_le (k : ℕ)
    {c G H : ℝ} (hc : 0 < c) (hG : 0 ≤ G) (hH : 0 < H) :
    ∃ q A B β W₀ : ℝ, 0 < q ∧ 0 < A ∧ 1 ≤ B ∧ 0 < β ∧ 1 ≤ W₀ ∧
      ∀ (n W : ℕ), 3 ≤ n+1 → W₀ ≤ (W:ℝ) → (n+1:ℝ) ≤ H*W →
      ∀ (D : Finset J[n]), Fin.last n ∈ D →
      ∀ q' ≤ q, ∀ (δ : J[n] → ℝ), 0 ≤ δ (Fin.last n) →
      (∫⁻ Y : J[n] → U[k], crossoverCompactAngularCutEnvelope D W c q' G δ
        (ginibreRingAngularIncrement Y) ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) ≤
        ENNReal.ofReal (A*(W:ℝ)^Fintype.card K[k]*B^D.card*
          Real.exp (-β*(W:ℝ)*∑ i ∈ D, δ i)) *
          crossoverCompactAngularTangentVolume k n W := by
  let p := c/2
  have hp : 0 < p := half_pos hc
  obtain ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,hSector⟩ :=
    exists_crossoverCompactClosedAngularCutIntegral_le k hc hp hG
  let d := Fintype.card K[k]
  let θ := ginibreFlatCompactVolumeConstant (k+1)
  let s := (min ((1:ℝ)/9) a)⁻¹
  let P := (Real.sqrt s)^(3*d)
  let R := Real.sqrt (3*Real.pi*H)^d
  let E := Real.exp (C*H)
  let K := C₀/θ
  let A := K⁻¹*E*R
  let B := max 1 (K*P)
  let β := p/2
  let W₁ := max (max 1 W₀) (4*G/c)
  have hθ : 0 < θ := Real.exp_pos _
  have hs : 0 < s := inv_pos.mpr (lt_min (by norm_num) ha)
  have hP : 0 < P := pow_pos (Real.sqrt_pos_of_pos hs) _
  have hR : 0 < R := by unfold R; positivity
  have hE : 0 < E := Real.exp_pos _
  have hK : 0 < K := div_pos hC₀ hθ
  have hA : 0 < A := by unfold A; positivity
  have hB : 1 ≤ B := le_max_left _ _
  have hβ : 0 < β := half_pos hp
  refine ⟨q,A,B,β,W₁,hq,hA,hB,hβ,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro n W hL hW hAspect D hD q' hq' δ hLast
  have hW₀' : W₀ ≤ (W:ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hW
  have hWone : (1:ℝ) ≤ W := ((le_max_left _ _).trans (le_max_left _ _)).trans hW
  have hWpos : (0:ℝ) < W := zero_lt_one.trans_le hWone
  have hFour : 4*G ≤ c*W := by
    have h : 4*G/c ≤ (W:ℝ) := (le_max_right _ _).trans hW
    simpa only [mul_comm] using (div_le_iff₀ hc).mp h
  have hRate : p*W + 2*G ≤ c*W := by unfold p; linarith
  rw [lintegral_crossoverCompactAngularCutEnvelope_height hL]
  let Z := crossoverCompactAngularTangentVolume k n W
  have hSector' := hSector n W hL hW₀' hRate D hD q' hq' δ
  change _ ≤ ENNReal.ofReal (Real.exp (-(p*W) * δ (Fin.last n))) *
    ((ENNReal.ofReal (Real.sqrt (Real.pi/(W:ℝ)))^d)⁻¹ *
      (∏ i : D.erase (Fin.last n), ENNReal.ofReal (C₀ * Real.exp (-(p/2)*(W:ℝ)*δ i.val)) *
        (ENNReal.ofReal θ)⁻¹) *
      ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) *
      ENNReal.ofReal (Real.sqrt (s^(3*D.card)))^d *
      ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/W))^d * Z) at hSector'
  have hV : (ENNReal.ofReal (Real.sqrt (Real.pi/(W:ℝ)))^d)⁻¹ ≤ ENNReal.ofReal ((W:ℝ)^d) := by
    have hv : 0 < Real.sqrt (Real.pi/(W:ℝ)) := by positivity
    rw [← ENNReal.ofReal_pow hv.le, ← ENNReal.ofReal_inv_of_pos (pow_pos hv d), ← inv_pow]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (inv_nonneg.mpr hv.le)
    rw [← Real.sqrt_inv, inv_div, Real.sqrt_le_left hWpos.le]
    exact (div_le_self hWpos.le (by linarith [Real.pi_gt_three])).trans
      (by nlinarith [mul_nonneg hWpos.le (sub_nonneg.mpr hWone)])
  have hAspect' : (n+1:ℝ)/W ≤ H := (div_le_iff₀ hWpos).mpr hAspect
  have hExp : ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) ≤ ENNReal.ofReal E :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAspect' hC.le))
  have hRadius : ENNReal.ofReal (Real.sqrt (3 * Real.pi * (n+1:ℝ)/W))^d ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by rw [mul_div_assoc]; gcongr)) d)
  have hRootPow (m : ℕ) : Real.sqrt (s^m) = (Real.sqrt s)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hs.le _), ih, pow_succ]
  have hPower : ENNReal.ofReal (Real.sqrt (s^(3*D.card)))^d = ENNReal.ofReal (P^D.card) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hRootPow, ← pow_mul, show P = (Real.sqrt s)^(3*d) from rfl,
      ← pow_mul]
    congr 2
    ring
  let D' := D.erase (Fin.last n)
  have hCard : D'.card + 1 = D.card := by
    change (D.erase (Fin.last n)).card + 1 = D.card
    rw [Finset.card_erase_of_mem hD]
    have := Finset.card_pos.mpr (show D.Nonempty from ⟨_,hD⟩)
    omega
  let S := ∑ i ∈ D', δ i
  have hSum : S + δ (Fin.last n) = ∑ i ∈ D, δ i := Finset.sum_erase_add D δ hD
  have hCharge : ENNReal.ofReal (Real.exp (-(p*W)*δ (Fin.last n))) *
      (∏ i : D', ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*δ i.val)) * (ENNReal.ofReal θ)⁻¹) ≤
      ENNReal.ofReal (K^D'.card*Real.exp (-β*(W:ℝ)*∑ i ∈ D, δ i)) := by
    have hEach (i : D') : ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*δ i.val)) *
        (ENNReal.ofReal θ)⁻¹ = ENNReal.ofReal (K*Real.exp (-β*(W:ℝ)*δ i.val)) := by
      rw [← ENNReal.ofReal_inv_of_pos hθ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀*Real.exp _)]
      congr 1
      unfold K β
      ring
    simp_rw [hEach]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_sum,
      ← Finset.mul_sum, Finset.univ_eq_attach, Finset.sum_attach]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm, ← Real.exp_add, ← hSum]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK.le _)
    apply Real.exp_le_exp.mpr
    change -(p*W)*δ (Fin.last n) + (-β*(W:ℝ))*S ≤ -β*(W:ℝ)*(S+δ (Fin.last n))
    unfold β
    nlinarith [mul_nonneg (mul_nonneg hp.le hWpos.le) hLast]
  have hKB : K^D'.card*P^D.card ≤ K⁻¹*B^D.card := by
    have hInv : K⁻¹ * K^D.card = K^D'.card := by
      calc
        _ = K⁻¹*(K*K^D'.card) := by rw [← hCard, pow_succ']
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
    have hEq : K^D'.card*P^D.card = K⁻¹*(K*P)^D.card := by
      rw [mul_pow, ← mul_assoc, hInv]
    rw [hEq]
    gcongr
    exact le_max_right _ _
  rw [hPower] at hSector'
  refine hSector'.trans ?_
  calc
    _ = (ENNReal.ofReal (Real.exp (-(p*W)*δ (Fin.last n))) *
          (∏ i : D', ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*δ i.val)) * (ENNReal.ofReal θ)⁻¹)) *
        ((ENNReal.ofReal (Real.sqrt (Real.pi/(W:ℝ)))^d)⁻¹ * ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) *
          ENNReal.ofReal (P^D.card) * ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/W))^d * Z) := by
      dsimp only [D']
      ac_rfl
    _ ≤ ENNReal.ofReal (K^D'.card*Real.exp (-β*(W:ℝ)*∑ i ∈ D, δ i)) *
        (ENNReal.ofReal ((W:ℝ)^d) * ENNReal.ofReal E * ENNReal.ofReal (P^D.card) * ENNReal.ofReal R * Z) := by
      gcongr
    _ = ENNReal.ofReal ((K^D'.card*P^D.card) * (E*R) * ((W:ℝ)^d) *
          Real.exp (-β*(W:ℝ)*∑ i ∈ D, δ i)) * Z := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (W:ℝ)^d),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (W:ℝ)^d*E),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (W:ℝ)^d*E*P^D.card),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K^D'.card*Real.exp _)]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKB (by positivity : 0 ≤ E*R)) (pow_nonneg hWpos.le _))
          (Real.exp_nonneg _)).trans_eq ?_
      unfold A d
      ring

end NHBandPoisson
