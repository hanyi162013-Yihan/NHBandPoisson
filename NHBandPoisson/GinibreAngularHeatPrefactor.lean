module

public import NHBandPoisson.GinibreAngularDeterminantNormalization
public import NHBandPoisson.GinibreFlatCompactAsymptotic

/-! Algebraically matching the heat-bridge normalization with the
Gaussian angular prefactor removes the time and filter parameters. -/

@[expose] public noncomputable section

namespace NHBandPoisson

set_option maxHeartbeats 1200000 in
theorem ginibreAngularHeatPrefactor_eq (l : ℕ) (d : ℝ)
    {W c Φ ck : ℝ} (hW : 0<W) (hc : 0<c) (hΦ : 0<Φ) (hck : 0<ck) :
    let L := ((l+1:ℕ):ℝ)
    let τ := (W*c)⁻¹
    let Δ := L^2*c^l*Φ^2
    Φ^(-d)*(ck*(2*Real.pi*τ)^(d/2))^(l+1)/(ck*(2*Real.pi*(L*τ))^(d/2)) =
      Δ^(-(d/2))*L^(d/2)*(ck*(2*Real.pi/W)^(d/2))^l := by
  intro L τ Δ
  let A := ck*(2*Real.pi*τ)^(d/2)
  let B := ck*(2*Real.pi*(L*τ))^(d/2)
  let G := ck*(2*Real.pi/W)^(d/2)
  have hL : 0<L := by unfold L; positivity
  have hτ : 0<τ := by unfold τ; positivity
  have hΔ : 0<Δ := by unfold Δ; positivity
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  have hG : 0<G := by unfold G; positivity
  have hT : Real.log (2*Real.pi*τ) = Real.log (2*Real.pi/W)-Real.log c := by
    unfold τ
    rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,
      Real.log_mul hW.ne' hc.ne',Real.log_div (by positivity) hW.ne']
    ring
  have hLT : Real.log (2*Real.pi*(L*τ)) = Real.log L+Real.log (2*Real.pi*τ) := by
    rw [show 2*Real.pi*(L*τ)=L*(2*Real.pi*τ) by ring,Real.log_mul hL.ne' (by positivity)]
  have hDL : Real.log Δ = 2*Real.log L+(l:ℝ)*Real.log c+2*Real.log Φ := by
    unfold Δ
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
  have hLA : Real.log A = Real.log ck+d/2*(Real.log (2*Real.pi/W)-Real.log c) := by
    unfold A
    rw [Real.log_mul hck.ne' (by positivity),Real.log_rpow (by positivity),hT]
  have hLB : Real.log B =
      Real.log ck+d/2*(Real.log L+Real.log (2*Real.pi/W)-Real.log c) := by
    unfold B
    rw [Real.log_mul hck.ne' (by positivity),Real.log_rpow (by positivity),hLT,hT]
    ring
  have hLG : Real.log G = Real.log ck+d/2*Real.log (2*Real.pi/W) := by
    unfold G
    rw [Real.log_mul hck.ne' (by positivity),Real.log_rpow (by positivity)]
  have hLeft : Real.log (Φ^(-d)*A^(l+1)/B) =
      (-d)*Real.log Φ+((l+1:ℕ):ℝ)*Real.log A-Real.log B := by
    rw [Real.log_div (by positivity) hB.ne',
      Real.log_mul (Real.rpow_pos_of_pos hΦ _).ne' (pow_pos hA _).ne',
      Real.log_rpow hΦ,Real.log_pow]
  have hRight : Real.log (Δ^(-(d/2))*L^(d/2)*G^l) =
      -(d/2)*Real.log Δ+d/2*Real.log L+(l:ℝ)*Real.log G := by
    rw [Real.log_mul (by positivity) (pow_pos hG _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hΔ _).ne' (Real.rpow_pos_of_pos hL _).ne',
      Real.log_rpow hΔ,Real.log_rpow hL,Real.log_pow]
  change Φ^(-d)*A^(l+1)/B = Δ^(-(d/2))*L^(d/2)*G^l
  have hLeftPos : 0 < Φ^(-d)*A^(l+1)/B := by positivity
  have hRightPos : 0 < Δ^(-(d/2))*L^(d/2)*G^l := by positivity
  apply Real.log_injOn_pos hLeftPos hRightPos
  rw [hLeft,hRight,hLA,hLB,hLG,hDL,Nat.cast_add,Nat.cast_one]
  ring

end NHBandPoisson
