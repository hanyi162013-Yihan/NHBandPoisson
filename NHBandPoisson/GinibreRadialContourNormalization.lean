module

public import NHBandPoisson.GinibreOffChartGaussianScales
public import NHBandPoisson.GinibreHaarRadialContourError

/-! The radial contour error has the same cancellation of the Schur,
Wishart, and Gaussian powers of the width as the chart exclusions. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem radialContour_pow_le_exp {x L : ℝ} {j : ℕ}
    (hx : 0≤x) (hj : (j:ℝ)≤L) : x^j≤Real.exp (x*L) := by
  have hxe : x≤Real.exp x := by linarith only [Real.add_one_le_exp x]
  refine (pow_le_pow_left₀ hx hxe j).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hj hx).trans_eq (mul_comm _ _))

set_option maxHeartbeats 9300000 in
theorem exists_ginibreSchurHaarRadialRawBound_le_exp {k : ℕ} (hk : 0<k)
    {C K A CFrame : ℝ} (hC : 0<C) (hK : 1≤K) (hA : 0<A) (hFrame : 0≤CFrame) :
    ∃ B>0,∀ (l n : ℕ) (q : ℝ),q≤1 → ∀ (a : ℂ) (ρ σ : ℝ),
      let W := ((k+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let N := (k+n)*(l+1)
      let v₀ := W-(4*(k:ℝ)/3+1)
      let J₀ := L*(W*((k:ℝ)*‖a‖^2+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2)
      ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)*
      ENNReal.ofReal ((W/Real.pi)^(k*N)*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*
      (ginibreAlignedWishartMass W (‖a‖^2) k n)^(l+1)*
      ((complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹)*
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) (k+n))*
      (ENNReal.ofReal (W^(-((k:ℝ)^2/2))))^l*
      ENNReal.ofReal (Real.pi^(Fintype.card (FlagLowerEntry k))*(C*L*K^(l+1))*A^l*
        Real.exp (J₀-W*(k:ℝ)*L*‖a‖^2-σ*W+CFrame*(l+1:ℝ)))≤
      ENNReal.ofReal ((W*L)^(k*k)*Real.exp (-σ*W+B*L+
        (k:ℝ)*(W*L)*(‖a‖^2-q)+4*(k:ℝ)^5*(W*L)*ρ)) := by
  let b := (k:ℝ)^2/2
  let D := (2*Real.pi)^((k:ℝ)/2)*Real.pi^((k:ℝ)*((k:ℝ)-1)/2)
  let F := (complexWishartSquareDensityConstant k).toReal
  let P := Real.pi⁻¹^k*Real.pi^(Fintype.card (FlagLowerEntry k))*C
  let S := (4*(k:ℝ)/3+1)*(k:ℝ)
  let B := (k:ℝ)*Real.log 2+CFrame+S+D*A+F*K+P+1
  have hD : 0≤D := by unfold D; positivity
  have hP : 0≤P := by unfold P; positivity
  have hF : 0≤F := ENNReal.toReal_nonneg
  have hK₀ : 0≤K := zero_le_one.trans hK
  have hB : 0<B := by unfold B S; positivity
  refine ⟨B,hB,?_⟩
  intro l n q hq₁ a ρ σ W L N v₀ J₀
  have hW' : 0<k+n := hk.trans_le (Nat.le_add_right k n)
  have hW : 0<W := Nat.cast_pos.mpr hW'
  have hL₁ : (1:ℝ)≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  let Z := -σ*W+(k:ℝ)*(W*L)*(‖a‖^2-q)+4*(k:ℝ)^5*(W*L)*ρ
  let E := Z+(CFrame+(k:ℝ)*Real.log 2+S*q)*L
  let Q := ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)
  let Y := (complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹
  let G := ginibreFlatPositiveFrameGaussianVolume k (l+1) (k+n)
  let A₁ := ENNReal.ofReal ((W/Real.pi)^(k*N)*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))
  let M := ginibreAlignedWishartMass W (‖a‖^2) k n
  let F₀ := complexWishartSquareDensityConstant k
  let cπ := Real.pi^(Fintype.card (FlagLowerEntry k))
  let E₀ := J₀-W*(k:ℝ)*L*‖a‖^2-σ*W+CFrame*(l+1:ℝ)
  let A₂ := (W^(-b))^l
  let J := (k:ℝ)*(W*L)*(‖a‖^2-q)+(4*(k:ℝ)/3+1)*(k:ℝ)*L*q
  have hNorm : Q*A₁*M^(l+1)*Y=
      ENNReal.ofReal (W^(k*k*(l+1))*Real.pi⁻¹^k*Real.exp J)*F₀^(l+1) := by
    simpa only [Nat.cast_succ,Q,A₁,M,Y,N,v₀,F₀,J,L,W] using
      ginibreOffChart_width_normalization_eq k l n hW' q (‖a‖^2)
  have hScales : W^(k*k*(l+1))*G*A₂=L^b*D^l*W^(k*k) := by
    simpa only [W,L,G,A₂,b,D,Nat.cast_succ] using ginibreOffChart_gaussian_scales_mul_eq k l hW'
  have hG : 0≤G := (ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW').le
  have hcπ : 0≤cπ := by unfold cπ; positivity
  have hF₀ : F₀=ENNReal.ofReal F :=
    (ENNReal.ofReal_toReal (complexWishartSquareDensityConstant_ne_top k)).symm
  have hExp : J+E₀=E := by
    unfold J E₀ J₀ E Z S
    have hLcast : (l+1:ℝ)=L := by unfold L; push_cast; rfl
    rw [hLcast]
    ring
  change Q*A₁*M^(l+1)*Y*ENNReal.ofReal G*(ENNReal.ofReal (W^(-b)))^l*
    ENNReal.ofReal (cπ*(C*L*K^(l+1))*A^l*Real.exp E₀)≤_
  rw [hNorm,hF₀,← ENNReal.ofReal_pow hF,← ENNReal.ofReal_pow (by positivity : 0≤W^(-b))]
  change ENNReal.ofReal _*ENNReal.ofReal _*ENNReal.ofReal G*ENNReal.ofReal A₂*ENNReal.ofReal _≤_
  repeat' rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hLpow : L^b≤L^(k*k) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hL₁ ?_
    unfold b
    push_cast
    nlinarith only [sq_nonneg (k:ℝ)]
  have hl : (l:ℝ)≤L := by unfold L; exact_mod_cast Nat.le_succ l
  have hKpow : (F*K)^(l+1)≤Real.exp (F*K*L) :=
    radialContour_pow_le_exp (mul_nonneg hF hK₀) le_rfl
  have hDpow : (D*A)^l≤Real.exp (D*A*L) :=
    radialContour_pow_le_exp (mul_nonneg hD hA.le) hl
  have hPL : P≤Real.exp (P*L) := by
    simpa only [pow_one] using radialContour_pow_le_exp (j:=1) hP (by simpa only [Nat.cast_one] using hL₁)
  have hLP : L≤Real.exp L := by linarith only [Real.add_one_le_exp L]
  have hCost : E+D*A*L+F*K*L+P*L+L≤Z+B*L := by
    have hS : 0≤S := by unfold S; positivity
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq₁ hS) hL₀.le
    unfold E B
    nlinarith only [h]
  calc
    _ = (W^(k*k*(l+1))*G*A₂)*(Real.pi⁻¹^k*cπ*C)*L*
          (F*K)^(l+1)*A^l*Real.exp (J+E₀) := by rw [mul_pow F K,Real.exp_add J E₀]; ring
    _ = (L^b*W^(k*k))*((D*A)^l*(F*K)^(l+1)*P*L)*Real.exp E := by
      rw [hScales,hExp,mul_pow D A]
      unfold P cπ
      ring
    _ ≤ (L^(k*k)*W^(k*k))*
          (Real.exp (D*A*L)*Real.exp (F*K*L)*Real.exp (P*L)*Real.exp L)*Real.exp E := by
      gcongr
    _ = (W*L)^(k*k)*Real.exp (E+D*A*L+F*K*L+P*L+L) := by
      rw [mul_pow,← Real.exp_add,← Real.exp_add,← Real.exp_add,mul_assoc,← Real.exp_add]
      congr 1
      · ring
      · congr 1
        ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (hCost.trans_eq (by unfold Z; ring))


set_option maxHeartbeats 11000000 in
theorem exists_ginibreSchurHaarRadialContourError_le_exp {k : ℕ} {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hk : 0<k) :
    ∃ (Θ σ C : ℝ) (W₀ : ℕ),0<Θ ∧ 0<σ ∧ 0<C ∧ 0<W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 → W₀≤k+n → 4*(k*k)≤k+n → 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ (d : (Fin k⊕Fin m)≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (z : Fin k→ℂ) (a : ℂ) {ρ θ : ℝ},
        (∀ j,‖z j‖≤1) → ‖a‖^2≤1-δ → ginibreSchurGeometricSquaredRadius z≤1-δ →
        0≤ρ → (∀ j,‖z j-a‖≤min Θ ρ) → θ≤Θ^2 →
        let W := ((k+n:ℕ):ℝ)
        let L := ((l+1:ℕ):ℝ)
        let q := ginibreSchurGeometricSquaredRadius z
        ginibreSchurHaarRadialContourError d p z θ≤
          ENNReal.ofReal ((W*L)^(k*k)*Real.exp (-σ*W+C*L+
            (k:ℝ)*(W*L)*(‖a‖^2-q)+4*(k:ℝ)^5*(W*L)*ρ)) := by
  obtain ⟨Θ,σ,C,K,A,CFrame,W₀,hΘ,hσ,hC,hK,hA,hFrame,hW₀,H⟩ :=
    exists_ginibreSchurHaarRadialContourError_le hδ hδ' hk
  obtain ⟨B,hB,HB⟩ := exists_ginibreSchurHaarRadialRawBound_le_exp hk hC hK hA hFrame
  refine ⟨Θ,σ,B,W₀,hΘ,hσ,hB,hW₀,?_⟩
  intro l n m hL hWide hLarge hWidth d p z a ρ θ hz ha hq hρ hNear hθ W L q
  have h := H hL hWide hLarge hWidth d p z a hz ha hq hρ hNear hθ
  exact h.trans (HB l n q (hq.trans (sub_le_self _ hδ.le)) a ρ σ)

end NHBandPoisson
