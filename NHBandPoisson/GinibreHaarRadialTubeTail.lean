module

public import NHBandPoisson.GinibreTranslatedRadialAngularTail
public import NHBandPoisson.GinibreRadialContourNormalization

/-! The translated radial tube error in the original Schur flag
integral retains the inverse-width exponential decay. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "R[" m "]" => F⊕Fin m
local notation "L[" l "]" => Fin (l+1)
local notation "T" => FlagLowerEntry (k+1)→ℂ

def ginibreSchurHaarTranslatedTubeError {l n m : ℕ}
    (d : R[m]≃Site (k+1+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
    (z : F→ℂ) (r θ : ℝ) : ℝ≥0∞ :=
  let W := k+1+n
  let A (v : T) := schurFlagUpperOfSpectral z v
  let ν := Measure.pi (fun _ : L[l] ↦ complexUnitaryHaar F)
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) (k+1))*
    (∫⁻ u : ComplexUnitary R[m],(∫⁻ v : T,
      schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
        ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (A v)*
      (∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,
        ‖ginibreRadialTranslatedTubeError d u z (A v) r Y‖ₑ ∂ν))
      ∂complexUnitaryHaar R[m])

set_option maxHeartbeats 7000000 in
theorem exists_ginibreSchurHaarTranslatedTubeError_le_exp {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ Θ>0,∀ {r : ℝ},0<r →
    ∃ (σ B : ℝ) (W₀ : ℕ),0<σ ∧ 0<B ∧ 0<W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 → W₀≤k+1+n →
      4*(2*ginibreRingSpecialDimension (k+1) l)≤k+1+n →
      4*(k+1:ℝ)/3+1≤((k+1+n:ℕ):ℝ) →
      ∀ (d : R[m]≃Site (k+1+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k+1) (schurFlagReindexedRingSupport d))
        (z : F→ℂ) (a : ℂ) {ρ θ : ℝ},
      (∀ j,‖z j‖≤1) → ‖a‖^2≤1-δ → ginibreSchurGeometricSquaredRadius z≤1-δ → 0≤ρ →
      (∀ j,‖z j-a‖≤min Θ ρ) → θ≤Θ^2 →
      let W := ((k+1+n:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let q := ginibreSchurGeometricSquaredRadius z
      ginibreSchurHaarTranslatedTubeError d p z r θ≤
        ENNReal.ofReal ((W*L)^((k+1)*(k+1))*Real.exp
          (-σ*W+B*L+(k+1:ℝ)*(W*L)*(‖a‖^2-q)+4*(k+1:ℝ)^5*(W*L)*ρ)) := by
  let K := ((k+1:ℕ):ℝ)
  let b := K^2/2
  have hK : 0<K := by unfold K; positivity
  obtain ⟨Θ,c,hΘ,hc,H⟩ :=
    exists_lintegral_ginibreRadialTranslatedTubeError_uniform_chart (k:=k) (sub_lt_self _ hδ)
  refine ⟨Θ,hΘ,?_⟩
  intro r hr
  obtain ⟨σ,C,hσ,hC,H⟩ := H hr
  obtain ⟨W₀,CFrame,hW₀,hFrame,HH⟩ := exists_lintegral_ginibreHaarSchurCostEnvelope_le hδ (k+1)
  let A := (20*K^3)^((k+1)*(k+1))*Real.Gamma (b+1)*(2*c)^(-b)
  let K₀ := Real.exp C
  have hA : 0<A := by
    unfold A
    exact mul_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by unfold b; positivity))) (by positivity)
  have hK₀ : 1≤K₀ := Real.one_le_exp_iff.mpr hC.le
  obtain ⟨B,hB,HB⟩ := exists_ginibreSchurHaarRadialRawBound_le_exp
    (Nat.succ_pos k) (C:=1) zero_lt_one hK₀ hA hFrame
  refine ⟨σ,B,W₀,hσ,hB,hW₀,?_⟩
  intro l n m hL hWide hDegree hWidth d p z a ρ θ hz ha hBulk hρ hNear hθ w L q
  let W := k+1+n
  let N := W*(l+1)
  let v₀ := w-(4*K/3+1)
  let γ := complexUnitaryHaar R[m]
  let ν := Measure.pi (fun _ : L[l] ↦ complexUnitaryHaar F)
  let S := schurFlagReindexedRingSupport d
  let A₀ (v : T) := schurFlagUpperOfSpectral z v
  let α (u : ComplexUnitary R[m]) (v : T) := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (A₀ v)
  let f (u : ComplexUnitary R[m]) (v : T) :=
    schurFlagRowConstraintDensity S p ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (A₀ v)
  let g (u : ComplexUnitary R[m]) (v : T) := ENNReal.ofReal (Real.exp ((4*K/3)*α u v))
  let I (u : ComplexUnitary R[m]) (v : T) :=
    ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,‖ginibreRadialTranslatedTubeError d u z (A₀ v) r Y‖ₑ ∂ν
  let U := ginibreWishartTiltMass w (k+1) n
  let M := ginibreAlignedWishartMass w (‖a‖^2) (k+1) n
  let J₀ := L*(w*(K*‖a‖^2+4*K^5*ρ)+K*Real.log 2)
  let e := J₀-w*K*L*‖a‖^2-σ*w
  let E := ENNReal.ofReal (L*K₀^(l+1)*A^l*Real.exp e)
  let P := M^(l+1)*(ENNReal.ofReal (w^(-b)))^l*E
  have hW : 0<W := by unfold W; omega
  have hw : 0<w := Nat.cast_pos.mpr hW
  have hL₁ : 1≤L := by unfold L; exact_mod_cast Nat.succ_pos l
  have hFactor (u : ComplexUnitary R[m]) (v : T)
      (hMass : ∀ i,(schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i).PosDef) :
      I u v≤P*g u v := by
    have h := H hL hDegree d u hMass z (A₀ v) a hz ha hρ hNear hθ
    dsimp only at h
    let s := (4*K/3)*α u v
    have hChange : I u v≤ENNReal.ofReal (U.toReal^(l+1)*Real.exp (J₀+s+C*(l+1:ℝ)-σ*w))*
        (ENNReal.ofReal (A*w^(-b)))^l := by
      have hScale : (20*K^3)^((k+1)*(k+1))*Real.Gamma (b+1)*(2*(c*w))^(-b)=A*w^(-b) := by
        unfold A
        rw [← mul_assoc (2:ℝ) c w,Real.mul_rpow (by positivity) hw.le]
        ring
      rw [← hScale]
      simpa only [I,U,K,J₀,s,α,b,w,L,Nat.cast_mul,Nat.cast_succ,pow_two] using h
    have hL' : (l+1:ℝ)=L := by unfold L; rw [Nat.cast_succ]
    have hPow :
        U.toReal^(l+1)*Real.exp (J₀+s+C*(l+1:ℝ)-σ*w)=
          (U.toReal*Real.exp (w*‖a‖^2*K))^(l+1)*(K₀^(l+1)*Real.exp e)*Real.exp s := by
      unfold K₀
      rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
      calc
        _ = U.toReal^(l+1)*(Real.exp (((l+1:ℕ):ℝ)*(w*‖a‖^2*K))*
            Real.exp (((l+1:ℕ):ℝ)*C)*Real.exp e*Real.exp s) := by
          rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
          congr 2
          unfold e L
          push_cast
          ring
        _ = _ := by ring
    have hU : U≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
    have hAligned : ENNReal.ofReal (U.toReal*Real.exp (w*‖a‖^2*K))=M := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hU]
      rfl
    rw [hPow] at hChange
    refine hChange.trans ?_
    have hConst : (K₀^(l+1)*Real.exp e)*A^l≤L*K₀^(l+1)*A^l*Real.exp e := by
      have h := mul_le_mul_of_nonneg_right hL₁
        (show 0≤K₀^(l+1)*A^l*Real.exp e by positivity)
      calc
        _ = 1*(K₀^(l+1)*A^l*Real.exp e) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have hScale :
        (ENNReal.ofReal (A*w^(-b)))^l=(ENNReal.ofReal A)^l*(ENNReal.ofReal (w^(-b)))^l := by
      rw [ENNReal.ofReal_mul hA.le,mul_pow]
    have hAlignedPow : ENNReal.ofReal ((U.toReal*Real.exp (w*‖a‖^2*K))^(l+1)*
        (K₀^(l+1)*Real.exp e)*Real.exp s)=
        M^(l+1)*ENNReal.ofReal (K₀^(l+1)*Real.exp e)*ENNReal.ofReal (Real.exp s) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity),hAligned]
    have hConst' : ENNReal.ofReal (K₀^(l+1)*Real.exp e)*(ENNReal.ofReal A)^l≤E := by
      rw [← ENNReal.ofReal_pow hA.le,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hConst
    rw [hScale,hAlignedPow]
    unfold P g
    have hGroup (a b c d e : ℝ≥0∞) : a*b*c*(d*e)=a*e*(b*d)*c := by ac_rfl
    rw [hGroup]
    exact mul_le_mul' (mul_le_mul' le_rfl hConst') le_rfl
  have hP : P≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (ginibreAlignedWishartMass_ne_top _ _ _ _))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top
  have hLocal : ∀ᵐ u ∂γ,(∫⁻ v,f u v*I u v)≤P*∫⁻ v,f u v*g u v := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right (k+1) n)] with u hu
    rw [← lintegral_const_mul' _ _ hP]
    refine lintegral_mono fun v ↦ ?_
    rw [← mul_left_comm (f u v)]
    exact mul_le_mul' le_rfl (hFactor u v hu)
  have hFrameBound := HH hL (Nat.succ_pos k) hWide (by simpa only [Nat.cast_succ] using hWidth) d p z hBulk
  let V := ENNReal.ofReal (schurFlagReferenceVolumeFactor N (k+1))
  let D := ENNReal.ofReal (((W:ℝ)/Real.pi)^((k+1)*N)*Real.exp (-v₀*(K*(l+1:ℝ)*q)))
  let Y := (complexWishartDensityConstant (k+1) n)^(l+1)*(complexWishartDensityConstant (k+1) (N-(k+1)))⁻¹
  let G := ginibreFlatPositiveFrameGaussianVolume (k+1) (l+1) W
  let cπ := Real.pi^(Fintype.card (FlagLowerEntry (k+1)))
  have hG : 0≤G := (ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW).le
  change V*(∫⁻ u,(∫⁻ v,f u v*I u v) ∂γ)≤_
  have hAggregate := mul_le_mul' (a:=V) le_rfl (lintegral_mono_ae hLocal)
  rw [lintegral_const_mul' _ _ hP] at hAggregate
  refine hAggregate.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hFrameBound)).trans ?_)
  rw [← ENNReal.ofReal_pow Real.pi_pos.le]
  change V*(P*(D*ENNReal.ofReal cπ*(Y*ENNReal.ofReal (G*Real.exp (CFrame*(l+1:ℝ))))))≤_
  have hMerge : E*ENNReal.ofReal cπ*ENNReal.ofReal (G*Real.exp (CFrame*(l+1:ℝ)))=
      ENNReal.ofReal G*ENNReal.ofReal (cπ*(1*L*K₀^(l+1))*A^l*Real.exp (e+CFrame*(l+1:ℝ))) := by
    unfold E
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hG,Real.exp_add]
    congr 1
    ring
  calc
    _ = V*D*M^(l+1)*Y*(ENNReal.ofReal (w^(-b)))^l*
        (E*ENNReal.ofReal cπ*ENNReal.ofReal (G*Real.exp (CFrame*(l+1:ℝ)))) := by unfold P; ac_rfl
    _ = V*D*M^(l+1)*Y*ENNReal.ofReal G*(ENNReal.ofReal (w^(-b)))^l*
        ENNReal.ofReal (cπ*(1*L*K₀^(l+1))*A^l*Real.exp (e+CFrame*(l+1:ℝ))) := by rw [hMerge]; ac_rfl
    _ ≤ _ := by
      simpa only [w,W,L,N,V,D,Y,G,cπ,e,J₀,v₀,K,b,Nat.cast_succ] using
        HB l n q (hBulk.trans (sub_le_self _ hδ.le)) a ρ σ

end NHBandPoisson
