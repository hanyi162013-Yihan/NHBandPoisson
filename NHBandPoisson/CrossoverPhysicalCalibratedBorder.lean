module

public import NHBandPoisson.CrossoverPhysicalRawBorderDeterminant
public import NHBandPoisson.CrossoverPhysicalGaugedBorder

/-! The two finite normal scalings absorb the Fourier normalization
and leave only the extensive determinant ratio in front of the path
border. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "N" => P⊕P
local notation "B" => Matrix N N ℂ
local notation "D" => Matrix (I⊕I) N ℂ
local notation "Q" => Matrix N (I⊕I) ℂ
local notation "S" => Matrix (N⊕(I⊕I)) (N⊕(I⊕I)) ℂ
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "U" => ComplexUnitary F

def crossoverCalibratedBorderOutput (s : ℂ) (V : Q) : Q :=
  (Matrix.fromBlocks (1:Matrix P P ℂ) 0 0 (s⁻¹ • (1:Matrix P P ℂ)))*V

def crossoverCalibratedBorderInput (r s : ℂ) (C : D) : D :=
  C*(Matrix.fromBlocks (r • (1:Matrix P P ℂ)) 0 0 (((2/3:ℂ)*s) • (1:Matrix P P ℂ)))

def crossoverCalibratedBorder (r s : ℂ) (P₀ : A) (B₀ : S) : S :=
  Matrix.fromBlocks (-(1:B))
    (crossoverCalibratedBorderOutput s (B₀.toBlocks₁₂*P₀))
    (crossoverCalibratedBorderInput r s (P₀⁻¹*B₀.toBlocks₂₁))
    (P₀⁻¹*B₀.toBlocks₂₂*P₀)

set_option maxHeartbeats 1500000 in
theorem det_one_add_crossoverCalibratedBorder
    (r s : ℂ) (hs : s≠0) (P₀ : A) (hP : IsUnit P₀.det)
    (A₀ : A) (C : D) (V : Q) :
    (1+crossoverCalibratedBorder r s P₀ (Matrix.fromBlocks (-(1:B)) V C A₀)).det=
      (((2/3:ℂ)*r)^Fintype.card P)*(1+Matrix.fromBlocks (-(1:B)) V C A₀ : S).det := by
  let O : B := Matrix.fromBlocks (1:Matrix P P ℂ) 0 0 (s⁻¹ • (1:Matrix P P ℂ))
  let T : B := Matrix.fromBlocks (r • (1:Matrix P P ℂ)) 0 0 (((2/3:ℂ)*s) • (1:Matrix P P ℂ))
  let L : S := Matrix.fromBlocks O 0 0 P₀⁻¹
  let R : S := Matrix.fromBlocks T 0 0 P₀
  let A₁ : S := Matrix.fromBlocks 0 V C (1+A₀)
  have hMat : (1+crossoverCalibratedBorder r s P₀ (Matrix.fromBlocks (-(1:B)) V C A₀) : S)=L*A₁*R := by
    rw [← Matrix.fromBlocks_one]
    simp only [crossoverCalibratedBorder,crossoverCalibratedBorderInput,crossoverCalibratedBorderOutput,
      Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
      Matrix.fromBlocks_add,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      add_neg_cancel,zero_add,add_zero,L,R,A₁]
    have hInv : (P₀⁻¹*(1+A₀))*P₀=1+P₀⁻¹*A₀*P₀ := by
      rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.nonsing_inv_mul _ hP]
    rw [hInv]
    simp only [O,T,Matrix.mul_assoc]
  have hA₁ : A₁=1+Matrix.fromBlocks (-(1:B)) V C A₀ := by
    rw [← Matrix.fromBlocks_one]
    simp only [A₁,Matrix.fromBlocks_add,add_neg_cancel,zero_add]
  have hO : O.det=(s⁻¹)^Fintype.card P := by
    simp only [O,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_smul,mul_one]
  have hT : T.det=r^Fintype.card P*(((2/3:ℂ)*s)^Fintype.card P) := by
    simp only [T,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_one,mul_one]
  have hD : L.det*R.det=((2/3:ℂ)*r)^Fintype.card P := by
    simp only [L,R,Matrix.det_fromBlocks_zero₂₁,hO,hT,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    let p := Fintype.card P
    calc
      _ = (P₀.det⁻¹*P₀.det)*(((s⁻¹)^p*(((2/3:ℂ)*s)^p))*r^p) := by ac_rfl
      _ = _ := by
        rw [inv_mul_cancel₀ hP.ne_zero,one_mul,← mul_pow,← mul_pow]
        congr 1
        rw [mul_left_comm (s⁻¹),inv_mul_cancel₀ hs,mul_one]
  rw [hMat,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hD,hA₁]

set_option maxHeartbeats 2400000 in
theorem ginibreRingSpecialRadialFactor_normalized_eq_calibratedBorder
    (hL : 3≤l+1) (a : ℂ) (ha : ‖a‖^2<1) (z : F→ℂ) (x : X) (R : J→M) (y : J→U)
    (T Z : M) (ε : ℝ) (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • Z)
    (V : Matrix (J×F) (Fin ((k+1)*l)) ℂ) (hV : Vᴴ*V=1)
    (P₀ : A) (hP : IsUnit P₀.det) (s : ℂ) (hs : s≠0) :
    let Q₀ := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    V*Vᴴ+Q₀*Q₀ᴴ=1 →
    let G := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y a
    IsUnit G.det →
    let E := ginibreRingResidualBySite Q₀ T Z ε*ginibreRingCutAmplitudeTransfer Q₀
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let r := ((1-‖a‖^2:ℝ):ℂ)
    ginibreRingSpecialRadialFactor z (a • (1:M)+T) Q₀ V R y/
        (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^Fintype.card P =
      (G.det/G₀.det)*(1+crossoverCalibratedBorder r s P₀
        (crossoverPhysicalGaugedBorderNormalized x y G E)).det := by
  intro Q₀ hProj G hG E G₀ r
  let A₀ := crossoverRingUngaugeAugmented y G+ginibreResidualOffDiagonal E
  let B₀ := crossoverPhysicalGaugedBorderNormalized x y G E
  have hDet := ginibreRingSpecialRadialFactor_normalized_eq_rawBorder hL a ha z x R y T Z ε hz V hV hProj
  change _=(((2/3:ℂ)*r)^Fintype.card P)*
    ((crossoverPhysicalRawBorder x
      (ginibreRingUngaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y a+
        ginibreResidualOffDiagonal E)).det/G₀.det) at hDet
  rw [← crossoverRingUngaugeAugmented_eq,show crossoverRingUngaugeAugmented y G+ginibreResidualOffDiagonal E=A₀
    from rfl] at hDet
  have hBorder := det_crossoverPhysicalRawBorder_div_eq_gauged x y G E hG
  change (crossoverPhysicalRawBorder x A₀).det/G.det=(1+B₀).det at hBorder
  have hCal : (1+crossoverCalibratedBorder r s P₀ B₀).det=
      (((2/3:ℂ)*r)^Fintype.card P)*(1+B₀).det :=
    det_one_add_crossoverCalibratedBorder r s hs P₀ hP _ _ _
  rw [hDet,hCal,← hBorder]
  generalize (((2/3:ℂ)*r)^Fintype.card P) = c
  generalize (crossoverPhysicalRawBorder x A₀).det = t
  generalize G₀.det = v
  have hG₀ : G.det≠0 := hG.ne_zero
  simp only [div_eq_mul_inv]
  calc
    _ = (G.det*G.det⁻¹)*(c*(t*v⁻¹)) := by rw [mul_inv_cancel₀ hG₀,one_mul]
    _ = _ := by ac_rfl

end NHBandPoisson
