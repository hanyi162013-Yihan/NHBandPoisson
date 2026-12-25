module

public import NHBandPoisson.GrowingDensityRadialBetaDisk
public import NHBandPoisson.GrowingDensityMomentScales

/-! The finite disk estimates give the two error scales in
`eq:gd-primitive` once the good-box and moment rates are substituted. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem growingDensityRadialDisk_errorBudget_le {q W K C D δ M L t σ εMean εCov eDisk : ℝ}
    (hq : 0≤q) (hW : 1≤W) (hδ : 0<δ) (hK : 0≤K) (hC : 0≤C) (hD : 0≤D)
    (hM : 0≤M) (hL : 0≤L) (ht : t≤L*W^(-(6:ℝ)))
    (hDisk : eDisk≤L*W^(-(5:ℝ)))
    (hσ : σ≤L*W^(-(1/40:ℝ))) (hMean : εMean≤L*W^(-(1/40:ℝ)))
    (hCov : εCov≤L*W^(-(1/40:ℝ))) :
    let η := K*Real.sqrt (Real.log (2*W)/W)
    let S := 2*((2:ℝ)^(1/8:ℝ))*K
    eDisk+q*(C*η^3+3*D/W^2+((C+1)*(M+2/δ^2)*η+3*σ)/W)+
      q*(3*W+4+M+1/δ)*t+(q/W)*((2/3)*εMean+(1/3)*εCov) ≤
        q*(C*S^3+3*D+(C+1)*(M+2/δ^2)*S+(11+M+1/δ)*L)*W^(-(41/40:ℝ))+
          L*W^(-(5:ℝ)) := by
  intro η S
  let p := W^(-(1/40:ℝ))
  let s := W^(-(41/40:ℝ))
  have hw : 0<W := zero_lt_one.trans_le hW
  have hpDiv : p/W=s := by
    unfold p s
    calc
      _ = W^(-(1/40:ℝ))/W^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hw]; norm_num
  have hW2 : 1/W^2≤s := by
    rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hw.le]
    exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
  have hW5 : W^(-(5:ℝ))≤s := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
  have hW6 : W^(-(6:ℝ))≤s := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
  have hW6s : W*W^(-(6:ℝ))=W^(-(5:ℝ)) := by
    calc
      _ = W^(1:ℝ)*W^(-(6:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hw]; norm_num
  obtain ⟨_,hη,hηCube⟩ := growingDensityMoment_box_scale hW hK
  have hCub : C*η^3≤C*S^3*s := by
    have hEta' : η^3≤S^3*s := by
      have hEta'' : W*η^3≤S^3*p := hηCube
      rw [← hpDiv,← mul_div_assoc]
      exact (le_div_iff₀ hw).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hEta' hC).trans_eq (by ring)
  have hBeta : 3*D/W^2≤3*D*s := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hW2 (by positivity)
  let A := (C+1)*(M+2/δ^2)
  have hA : 0≤A := by unfold A; positivity
  have hScore : (A*η+3*σ)/W≤(A*S+3*L)*s := by
    have hη' : η≤S*p := hη
    have hσ' : σ≤L*p := hσ
    calc
      _ ≤ (A*(S*p)+3*(L*p))/W := div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hη' hA)
          (mul_le_mul_of_nonneg_left hσ' (by norm_num))) hw.le
      _ = _ := by rw [show A*(S*p)+3*(L*p)=(A*S+3*L)*p by ring,mul_div_assoc,hpDiv]
  have hTail : (3*W+4+M+1/δ)*t≤(7+M+1/δ)*L*s := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    have h1 : 3*W*(L*W^(-(6:ℝ)))≤3*L*s := by
      rw [show 3*W*(L*W^(-(6:ℝ)))=3*L*(W*W^(-(6:ℝ))) by ring,hW6s]
      exact mul_le_mul_of_nonneg_left hW5 (by positivity)
    have h2 : (4+M+1/δ)*(L*W^(-(6:ℝ)))≤(4+M+1/δ)*(L*s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW6 hL) (by positivity)
    exact (show (3*W+4+M+1/δ)*(L*W^(-(6:ℝ)))=
      3*W*(L*W^(-(6:ℝ)))+(4+M+1/δ)*(L*W^(-(6:ℝ))) by ring).le.trans
        ((add_le_add h1 h2).trans_eq (by ring))
  have hMom : (q/W)*((2/3)*εMean+(1/3)*εCov)≤q*L*s := by
    have h : (2/3)*εMean+(1/3)*εCov≤L*p := by
      linarith only [show εMean≤L*p from hMean,show εCov≤L*p from hCov]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [← hpDiv]
    ring
  have hLocal := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hCub hBeta) hScore) hq
  have hBad := mul_le_mul_of_nonneg_left hTail hq
  change _≤q*(C*S^3+3*D+A*S+(11+M+1/δ)*L)*s+L*W^(-(5:ℝ))
  calc
    _ ≤ L*W^(-(5:ℝ))+q*(C*S^3*s+3*D*s+(A*S+3*L)*s)+
        q*((7+M+1/δ)*L*s)+q*L*s :=
      add_le_add (add_le_add (add_le_add hDisk hLocal) (by simpa only [← mul_assoc] using hBad)) hMom
    _ = _ := by ring

end NHBandPoisson
