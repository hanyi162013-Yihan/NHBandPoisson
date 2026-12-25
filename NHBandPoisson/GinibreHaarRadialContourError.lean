module

public import NHBandPoisson.GinibreHaarSchurCostEnvelope
public import NHBandPoisson.GinibreGramAngularRadialError

/-! The translated radial contour error can be integrated over all
triangular entries and the full Haar flag. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "R[" m "]" => F⊕Fin m
local notation "J[" l "]" => Fin (l+1)
local notation "T" => FlagLowerEntry k→ℂ

def ginibreSchurHaarRadialContourError {l n m : ℕ}
    (d : R[m]≃Site (k+n) (l+1))
    (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d)) (z : F→ℂ) (θ : ℝ) :
    ℝ≥0∞ :=
  let W := k+n
  let ν := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F)
  let A (v : T) := schurFlagUpperOfSpectral z v
  ENNReal.ofReal (schurFlagReferenceVolumeFactor (W*(l+1)) k)*
    (∫⁻ g : ComplexUnitary R[m],(∫⁻ v : T,
      schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
        ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns g) (A v)*
      (∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,‖ginibreRingRadialReplacementError n z (A v)
        (ginibreRingCanonicalAmplitude d g) (ginibreRingCanonicalComplement d g) Y‖ₑ ∂ν))
        ∂complexUnitaryHaar R[m])

set_option maxHeartbeats 8700000 in
theorem exists_ginibreSchurHaarRadialContourError_le {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hk : 0<k) :
    ∃ (Θ σ C K A CFrame : ℝ) (W₀ : ℕ),
      0<Θ ∧ 0<σ ∧ 0<C ∧ 1≤K ∧ 0<A ∧ 0≤CFrame ∧ 0<W₀ ∧
      ∀ {l n m : ℕ},3≤l+1 → W₀≤k+n → 4*(k*k)≤k+n → 4*(k:ℝ)/3+1≤((k+n:ℕ):ℝ) →
      ∀ (d : R[m]≃Site (k+n) (l+1))
        (p : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
        (z : F→ℂ) (a : ℂ) {ρ θ : ℝ},
        (∀ j,‖z j‖≤1) → ‖a‖^2≤1-δ → ginibreSchurGeometricSquaredRadius z≤1-δ →
        0≤ρ → (∀ j,‖z j-a‖≤min Θ ρ) → θ≤Θ^2 →
        let W := k+n
        let N := W*(l+1)
        let q := ginibreSchurGeometricSquaredRadius z
        let v₀ := (W:ℝ)-(4*(k:ℝ)/3+1)
        let J₀ := ((l+1:ℕ):ℝ)*((W:ℝ)*((k:ℝ)*‖a‖^2+4*(k:ℝ)^5*ρ)+(k:ℝ)*Real.log 2)
        ginibreSchurHaarRadialContourError d p z θ≤
          ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)*
          ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))*
          (ginibreAlignedWishartMass (W:ℝ) (‖a‖^2) k n)^(l+1)*
          (((complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹))*
          ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (l+1) W)*
          ((ENNReal.ofReal ((W:ℝ)^(-((k:ℝ)^2/2))))^l)*
          ENNReal.ofReal (Real.pi^(Fintype.card (FlagLowerEntry k))*
            (C*((l+1:ℕ):ℝ)*K^(l+1))*A^l*
            Real.exp (J₀-(W:ℝ)*(k:ℝ)*((l+1:ℕ):ℝ)*‖a‖^2-σ*W+CFrame*(l+1:ℝ))) := by
  obtain ⟨Θ,hΘ,c,hc,σ,hσ,C,hC,K,hK,HR⟩ :=
    exists_lintegral_ginibreGramRadialReplacementError_le hk (sub_nonneg.mpr hδ') (sub_lt_self _ hδ)
  obtain ⟨W₀,CFrame,hW₀,hFrame,HH⟩ := exists_lintegral_ginibreHaarSchurCostEnvelope_le hδ k
  let b := (k:ℝ)^2/2
  let A := (20*(k:ℝ)^3)^(k*k)*Real.Gamma (b+1)*(2*c)^(-b)
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hA : 0<A := by
    unfold A
    exact mul_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by unfold b; positivity))) (by positivity)
  refine ⟨Θ,σ,C,K,A,CFrame,W₀,hΘ,hσ,hC,hK,hA,hFrame,hW₀,?_⟩
  intro l n m hL hWide hLarge hWidth d p z a ρ θ hz ha hBulk hρ hNear hθ W N q v₀ J₀
  have hW : 0<W := hk.trans_le (Nat.le_add_right k n)
  let V := ENNReal.ofReal (schurFlagReferenceVolumeFactor N k)
  let D := ENNReal.ofReal (((W:ℝ)/Real.pi)^(k*N)*Real.exp (-v₀*((k:ℝ)*(l+1:ℝ)*q)))
  let Cw := (complexWishartDensityConstant k n)^(l+1)*(complexWishartDensityConstant k (N-k))⁻¹
  let G := ginibreFlatPositiveFrameGaussianVolume k (l+1) W
  let A₀ := ginibreWishartTiltMass (W:ℝ) k n
  let M₀ := ginibreAlignedWishartMass (W:ℝ) (‖a‖^2) k n
  let Ac := (ENNReal.ofReal ((W:ℝ)^(-b)))^l
  let E := ENNReal.ofReal ((C*((l+1:ℕ):ℝ)*K^(l+1))*A^l*
    Real.exp (J₀-(W:ℝ)*(k:ℝ)*((l+1:ℕ):ℝ)*‖a‖^2-σ*W))
  let ν := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F)
  let η := complexUnitaryHaar R[m]
  let B (u : ComplexUnitary R[m]) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u)
  let T₀ (v : T) := schurFlagUpperOfSpectral z v
  let α (u : ComplexUnitary R[m]) (v : T) := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) (T₀ v)
  let f (u : ComplexUnitary R[m]) (v : T) :=
    schurFlagRowConstraintDensity (schurFlagReindexedRingSupport d) p
      ((6*(W:ℝ≥0))⁻¹) (schurFlagUnitaryColumns u) (T₀ v)
  let I (u : ComplexUnitary R[m]) (v : T) := ∫⁻ Y in (ginibreAngularFieldFailure θ)ᶜ,
    ‖ginibreRingRadialReplacementError n z (T₀ v) (ginibreRingCanonicalAmplitude d u)
      (ginibreRingCanonicalComplement d u) Y‖ₑ ∂ν
  have hFactor (u : ComplexUnitary R[m]) (v : T) (hB : ∀ i,(B u i).PosDef) :
      I u v≤M₀^(l+1)*Ac*E*ENNReal.ofReal (Real.exp ((4*(k:ℝ)/3)*α u v)) := by
    have hSum : (∑ i,B u i)=1 := (sum_schurFlagRingBlockMass d _).trans (schurFlagUnitaryColumns_gram u)
    have hCost : ginibreSchurMassCost (B u) (T₀ v)=α u v := ginibreSchurMassCost_eq_ringSchurCost hL d _ _
    have h := HR l n m hL hLarge d (B u) hB hSum z (T₀ v) a ρ θ hz ha hρ hNear hθ
    simp only [hCost] at h
    have hW' : 0<(W:ℝ) := Nat.cast_pos.mpr hW
    have hTheta : (20*(k:ℝ)^3)^(k*k)*Real.Gamma (((k*k:ℕ):ℝ)/2+1)*
          (2*(c*(W:ℝ)))^(-(((k*k:ℕ):ℝ)/2))=A*(W:ℝ)^(-b) := by
      rw [show ((k*k:ℕ):ℝ)/2=b by unfold b; push_cast; ring]
      unfold A
      rw [← mul_assoc (2:ℝ) c (W:ℝ),Real.mul_rpow (by positivity) hW'.le]
      ring
    have hExp : (A₀.toReal^(l+1)*(C*((l+1:ℕ):ℝ)*K^(l+1)))*
        Real.exp (J₀+4*(k:ℝ)*((1/3)*α u v)-σ*W)=
        (A₀.toReal*Real.exp ((W:ℝ)*‖a‖^2*k))^(l+1)*
          ((C*((l+1:ℕ):ℝ)*K^(l+1))*Real.exp
            (J₀-(W:ℝ)*(k:ℝ)*((l+1:ℕ):ℝ)*‖a‖^2-σ*W))*
          Real.exp ((4*(k:ℝ)/3)*α u v) := by
      rw [mul_pow,← Real.exp_nat_mul]
      calc
        _ = (A₀.toReal^(l+1)*(C*((l+1:ℕ):ℝ)*K^(l+1)))*
            (Real.exp ((l+1:ℕ)*((W:ℝ)*‖a‖^2*k))*
             Real.exp (J₀-(W:ℝ)*(k:ℝ)*((l+1:ℕ):ℝ)*‖a‖^2-σ*W)*
             Real.exp ((4*(k:ℝ)/3)*α u v)) := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 2
          ring
        _ = _ := by ring
    refine (show I u v≤_ from h).trans_eq ?_
    rw [hTheta,hExp]
    have hm : A₀≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (complexWishartDeterminantTiltMass_ne_top _ _)
    have hM₀ : ENNReal.ofReal (A₀.toReal*Real.exp ((W:ℝ)*‖a‖^2*k))=M₀ := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hm]
      rfl
    unfold Ac E
    let e := J₀-(W:ℝ)*(k:ℝ)*((l+1:ℕ):ℝ)*‖a‖^2-σ*W
    let c₁ := C*((l+1:ℕ):ℝ)*K^(l+1)
    have hc₁ : 0≤c₁ := by unfold c₁; positivity
    have hGroup : ENNReal.ofReal (c₁*A^l*Real.exp e)=
        ENNReal.ofReal (c₁*Real.exp e)*(ENNReal.ofReal A)^l := by
      rw [show c₁*A^l*Real.exp e=(c₁*Real.exp e)*A^l by ring,
        ENNReal.ofReal_mul (mul_nonneg hc₁ (Real.exp_nonneg _)),ENNReal.ofReal_pow hA.le]
    change ENNReal.ofReal (((A₀.toReal*Real.exp ((W:ℝ)*‖a‖^2*k))^(l+1)*
        (c₁*Real.exp e))*Real.exp ((4*(k:ℝ)/3)*α u v))*
        (ENNReal.ofReal (A*(W:ℝ)^(-b)))^l=
      M₀^(l+1)*(ENNReal.ofReal ((W:ℝ)^(-b)))^l*
        ENNReal.ofReal (c₁*A^l*Real.exp e)*ENNReal.ofReal (Real.exp ((4*(k:ℝ)/3)*α u v))
    rw [hGroup,ENNReal.ofReal_mul hA.le,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),hM₀,mul_pow]
    have hPerm (a b c d e : ℝ≥0∞) : a*d*e*(b*c)=a*c*(d*b)*e := by ac_rfl
    exact hPerm _ _ _ _ _
  have hBound := HH hL hk hWide hWidth d p z hBulk
  let P := M₀^(l+1)*Ac*E
  have hP : P≠⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ginibreAlignedWishartMass_ne_top _ _ _ _))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top
  have hLocal : ∀ᵐ u ∂η,(∫⁻ v,f u v*I u v)≤P*∫⁻ v,f u v*
      ENNReal.ofReal (Real.exp ((4*(k:ℝ)/3)*α u v)) := by
    filter_upwards [ae_schurFlagRingBlockMass_posDef d hW (Nat.le_add_right k n)] with u hu
    rw [← lintegral_const_mul' P _ hP]
    refine lintegral_mono fun v ↦ ?_
    rw [← mul_left_comm (f u v)]
    exact mul_le_mul' le_rfl (hFactor u v hu)
  change V*(∫⁻ u,(∫⁻ v,f u v*I u v) ∂η)≤_
  apply (mul_le_mul' le_rfl (lintegral_mono_ae hLocal)).trans
  rw [lintegral_const_mul' _ _ hP]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hBound)).trans_eq ?_
  let e := J₀-(W:ℝ)*(k:ℝ)*((l+1:ℕ):ℝ)*‖a‖^2-σ*W
  let cπ := Real.pi^(Fintype.card (FlagLowerEntry k))
  let CG := ENNReal.ofReal (G*Real.exp (CFrame*(l+1:ℝ)))
  have hG : 0≤G := (ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW).le
  have hE : E*CG*ENNReal.ofReal cπ=ENNReal.ofReal G*
      ENNReal.ofReal (cπ*(C*((l+1:ℕ):ℝ)*K^(l+1))*A^l*Real.exp (e+CFrame*(l+1:ℝ))) := by
    unfold E CG
    rw [ENNReal.ofReal_mul hG,Real.exp_add e]
    repeat' rw [ENNReal.ofReal_mul (by positivity)]
    unfold e
    ac_rfl
  rw [← ENNReal.ofReal_pow Real.pi_pos.le]
  change V*(P*(D*ENNReal.ofReal cπ*(Cw*CG)))=_
  unfold P
  calc
    _ = V*D*M₀^(l+1)*Cw*Ac*(E*CG*ENNReal.ofReal cπ) := by ac_rfl
    _ = _ := by rw [hE]; unfold V D M₀ Cw Ac b G e cπ; ac_rfl

end NHBandPoisson
