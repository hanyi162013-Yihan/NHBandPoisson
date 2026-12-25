module

public import NHBandPoisson.GinibreFlatPositiveFrame
public import NHBandPoisson.GinibreWishartStirling

/-! The exact positive-frame beta normalization agrees with the flat Gaussian volume to order L/W. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

def ginibreFlatPositiveFrameGaussianLog (k L W : ℕ) : ℝ :=
  (k:ℝ)^2/2*Real.log L +
    ((L:ℝ)-1)*(ginibreWishartLogConstant k-(k:ℝ)^2/2*Real.log W)

theorem log_ginibreFlatPositiveFramePartition {k n p : ℕ} (hp : 0<p) :
    Real.log (ginibreFlatPositiveFramePartition (k:=k) (n:=n) (k+p)).toReal =
      ginibreFlatPositiveFrameGaussianLog k (n+1) (k+p)+
        ((n+1:ℝ)*ginibreWishartLogWidthError k p -
          ginibreWishartLogWidthError k ((k+p)*(n+1)-k)) := by
  let W := k+p
  let L := n+1
  let N := W*L
  let p' := N-k
  let a := (complexWishartDensityConstant k p)⁻¹
  let b := (complexWishartDensityConstant k p')⁻¹
  have hL : 0 < (L:ℝ) := by positivity
  have hW : 0 < (W:ℝ) := by exact_mod_cast Nat.add_pos_right k hp
  have hWN : W≤N := Nat.le_mul_of_pos_right W (Nat.succ_pos n)
  have hKN : k≤N := (Nat.le_add_right k p).trans hWN
  have hEq : k+p'=N := Nat.add_sub_of_le hKN
  have hPP' : p≤p' := (Nat.le_sub_iff_add_le hKN).mpr (by simpa only [add_comm p k] using hWN)
  have hp' : 0<p' := hp.trans_le hPP'
  have hA : 0<a.toReal := by
    unfold a
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos (complexWishartDensityConstant_ne_zero _ _)
      (complexWishartDensityConstant_ne_top _ _))
  have hB : 0<b.toReal := by
    unfold b
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos (complexWishartDensityConstant_ne_zero _ _)
      (complexWishartDensityConstant_ne_top _ _))
  have hLcast : (L:ℝ)=(n:ℝ)+1 := by simp [L]
  have hBi : b⁻¹=complexWishartDensityConstant k ((k+p)*(n+1)-k) := inv_inv _
  rw [ginibreFlatPositiveFramePartition_eq_wishartRatio,← hLcast,← hBi]
  change Real.log (ENNReal.ofReal ((L:ℝ)^(k*N))*a^L*b⁻¹).toReal = _
  have hbI : (b⁻¹).toReal=(b.toReal)⁻¹ := ENNReal.toReal_inv b
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,hbI,
    ENNReal.toReal_ofReal (by positivity),
    Real.log_mul (mul_pos (pow_pos hL _) (pow_pos hA _)).ne' (inv_pos.mpr hB).ne',
    Real.log_mul (pow_pos hL _).ne' (pow_pos hA _).ne',Real.log_pow,Real.log_pow,
    Real.log_inv b.toReal]
  have ha := log_complexWishartDensityConstant_inv (k:=k) hp
  have hb := log_complexWishartDensityConstant_inv (k:=k) hp'
  change Real.log a.toReal = _ at ha
  change Real.log b.toReal = _ at hb
  rw [hEq] at hb
  rw [ha,hb]
  change _ = ginibreFlatPositiveFrameGaussianLog k L W +
    ((L:ℝ)*ginibreWishartLogWidthError k p-ginibreWishartLogWidthError k p')
  unfold ginibreFlatPositiveFrameGaussianLog
  change (↑(k*N):ℝ)*Real.log L+
      (L:ℝ)*(((k:ℝ)*(W:ℝ)-(k:ℝ)^2/2)*Real.log W-(k:ℝ)*(W:ℝ)+
        ginibreWishartLogConstant k+ginibreWishartLogWidthError k p)+
      -(((k:ℝ)*(N:ℝ)-(k:ℝ)^2/2)*Real.log N-(k:ℝ)*(N:ℝ)+
        ginibreWishartLogConstant k+ginibreWishartLogWidthError k p') = _
  simp only [N,Nat.cast_mul,Real.log_mul hW.ne' hL.ne']
  ring

theorem abs_log_ginibreFlatPositiveFramePartition_sub_gaussianLog
    {k n p : ℕ} (hp : 0<p) (hk : k≤p) :
    |Real.log (ginibreFlatPositiveFramePartition (k:=k) (n:=n) (k+p)).toReal-
      ginibreFlatPositiveFrameGaussianLog k (n+1) (k+p)| ≤
        10*(k:ℝ)*((k:ℝ)^2+1)*(n+1:ℝ)/((k+p:ℕ):ℝ) := by
  let W := k+p
  let L := n+1
  let N := W*L
  let p' := N-k
  let C := 5*(k:ℝ)*((k:ℝ)^2+1)
  have hC : 0≤C := by positivity
  have hWN : W≤N := Nat.le_mul_of_pos_right W (Nat.succ_pos n)
  have hKN : k≤N := (Nat.le_add_right k p).trans hWN
  have hEq : k+p'=N := Nat.add_sub_of_le hKN
  have hPP' : p≤p' := (Nat.le_sub_iff_add_le hKN).mpr (by simpa only [add_comm p k] using hWN)
  have hW : 0 < (W:ℝ) := by exact_mod_cast Nat.add_pos_right k hp
  have hL : (1:ℝ)≤L := by exact_mod_cast Nat.succ_pos n
  have hE := abs_ginibreWishartLogWidthError_le hp hk
  have hE' := abs_ginibreWishartLogWidthError_le (hp.trans_le hPP') (hk.trans hPP')
  rw [hEq] at hE'
  have hErr : |ginibreWishartLogWidthError k p'| ≤ C/(W:ℝ) :=
    hE'.trans (div_le_div_of_nonneg_left hC hW (by exact_mod_cast hWN))
  have hLcast : (L:ℝ)=(n:ℝ)+1 := by simp [L]
  rw [log_ginibreFlatPositiveFramePartition hp,add_sub_cancel_left,← hLcast,
    show 10*(k:ℝ)*((k:ℝ)^2+1) = 2*C by unfold C; ring]
  change |(L:ℝ)*ginibreWishartLogWidthError k p-ginibreWishartLogWidthError k p'|≤2*C*(L:ℝ)/(W:ℝ)
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤(L:ℝ))]
  calc
    _ ≤ (L:ℝ)*(C/(W:ℝ))+C/(W:ℝ) := by gcongr
    _ ≤ (L:ℝ)*(C/(W:ℝ))+(L:ℝ)*(C/(W:ℝ)) :=
      add_le_add_right (le_mul_of_one_le_left (by positivity) hL) _
    _ = _ := by ring

def ginibreFlatPositiveFrameGaussianVolume (k L W : ℕ) : ℝ :=
  let singleVolume : ℝ := (2*Real.pi)^((k:ℝ)/2) * Real.pi^((k:ℝ)*((k:ℝ)-1)/2) *
    (W:ℝ)^(-((k:ℝ)^2/2))
  ((L:ℝ)^((k:ℝ)^2/2)) * singleVolume^(L-1)

theorem ginibreFlatPositiveFrameGaussianVolume_pos (k : ℕ) {L W : ℕ}
    (hL : 0<L) (hW : 0<W) : 0<ginibreFlatPositiveFrameGaussianVolume k L W := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  unfold ginibreFlatPositiveFrameGaussianVolume
  dsimp only
  positivity

theorem log_ginibreFlatPositiveFrameGaussianVolume (k : ℕ) {L W : ℕ}
    (hL : 0<L) (hW : 0<W) :
    Real.log (ginibreFlatPositiveFrameGaussianVolume k L W) =
      ginibreFlatPositiveFrameGaussianLog k L W := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hW' : 0 < (W:ℝ) := by exact_mod_cast hW
  unfold ginibreFlatPositiveFrameGaussianVolume ginibreFlatPositiveFrameGaussianLog ginibreWishartLogConstant
  dsimp only
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_rpow hL',Real.log_rpow (by positivity : 0<2*Real.pi),Real.log_rpow Real.pi_pos,
    Real.log_rpow hW',Nat.cast_sub (show 1≤L from hL),Nat.cast_one]
  ring

theorem abs_ginibreFlatPositiveFramePartition_div_gaussianVolume_sub_one
    {k n p : ℕ} (hp : 0<p) (hk : k≤p)
    (hSmall : 10*(k:ℝ)*((k:ℝ)^2+1)*(n+1:ℝ)/((k+p:ℕ):ℝ)≤1) :
    |(ginibreFlatPositiveFramePartition (k:=k) (n:=n) (k+p)).toReal /
        ginibreFlatPositiveFrameGaussianVolume k (n+1) (k+p)-1| ≤
      20*(k:ℝ)*((k:ℝ)^2+1)*(n+1:ℝ)/((k+p:ℕ):ℝ) := by
  let Z := ginibreFlatPositiveFramePartition (k:=k) (n:=n) (k+p)
  let G := ginibreFlatPositiveFrameGaussianVolume k (n+1) (k+p)
  let E := 10*(k:ℝ)*((k:ℝ)^2+1)*(n+1:ℝ)/((k+p:ℕ):ℝ)
  have hZ : 0<Z.toReal := by
    unfold Z
    rw [ginibreFlatPositiveFramePartition_eq_wishartRatio,ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity)]
    have h (r : ℕ) : 0 < (complexWishartDensityConstant k r).toReal :=
      ENNReal.toReal_pos (complexWishartDensityConstant_ne_zero _ _)
        (complexWishartDensityConstant_ne_top _ _)
    refine mul_pos (mul_pos (pow_pos (by positivity) _) (pow_pos (inv_pos.mpr (h p)) _)) (h _)
  have hG : 0<G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) (Nat.add_pos_right _ hp)
  have hRatio : 0 < Z.toReal/G := div_pos hZ hG
  let e := Real.log (Z.toReal/G)
  have hErr : |e|≤E := by
    unfold e
    rw [Real.log_div hZ.ne' hG.ne',
      log_ginibreFlatPositiveFrameGaussianVolume _ (Nat.succ_pos _) (Nat.add_pos_right _ hp)]
    exact abs_log_ginibreFlatPositiveFramePartition_sub_gaussianLog hp hk
  change |Z.toReal/G-1|≤_
  rw [← Real.exp_log hRatio]
  calc
    _ ≤ 2*|e| := Real.abs_exp_sub_one_le (hErr.trans hSmall)
    _ ≤ 2*E := mul_le_mul_of_nonneg_left hErr (by norm_num)
    _ = _ := by unfold E; ring

end NHBandPoisson
