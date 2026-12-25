module

public import NHBandPoisson.GinibreMicroscopicExponentialError
public import NHBandPoisson.GinibreClosedHaarHeightReadout
public import NHBandPoisson.GinibreCyclicHeatChartCover
public import Mathlib.Topology.TietzeExtension

/-! On the closed angular chart, the microscopic source is a continuous
mark in the original increments. -/

@[expose] public noncomputable section

open Set Matrix
open scoped BigOperators Matrix.Norms.Operator BoundedContinuousFunction

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

private theorem continuous_ginibreMatrix_inv_comp {X : Type*} [TopologicalSpace X]
    {A : X → M} (hA : Continuous A) (h : ∀ x, (A x).det≠0) :
    Continuous (fun x ↦ (A x)⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact (hA.matrix_det.inv₀ h).smul hA.matrix_adjugate

theorem continuous_ginibreCenteredMicroscopicTrace_comp {X : Type*} [TopologicalSpace X]
    (a : ℂ) (v : Fin k → ℂ) (W : ℝ) (Y : X → Fin (l+1) → G)
    (hY : Continuous Y) (hDet : ∀ x i, IsUnit (ginibreRingRadialAngularFactor (Y x) i).det) :
    Continuous (fun x ↦ ginibreCenteredMicroscopicTrace a v W (Y x)) := by
  let y (i : Fin (l+1)) (x : X) : M := (Y x i).val
  have hy (i : Fin (l+1)) : Continuous (y i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp hY)
  let L (i : Fin (l+1)) (x : X) := ginibreRingAngularLower (Y x) i
  let Γ (i : Fin (l+1)) (x : X) := ginibreRingRadialAngularFactor (Y x) i
  have hL (i : Fin (l+1)) : Continuous (L i) := (continuous_ginibreRingAngularLower i).comp hY
  have hΓ (i : Fin (l+1)) : Continuous (Γ i) := (hL i).matrix_mul (hy i)
  have hΓ' (i : Fin (l+1)) : Continuous (fun x ↦ (Γ i x)⁻¹) :=
    continuous_ginibreMatrix_inv_comp (hΓ i) (fun x ↦ (hDet x i).ne_zero)
  have hL' (i : Fin (l+1)) : Continuous (fun x ↦ (L i x)⁻¹) := by
    apply continuous_ginibreMatrix_inv_comp (hL i)
    intro x
    have hd : (L i x).det*(y i x).det≠0 := by
      rw [← Matrix.det_mul]
      exact (hDet x i).ne_zero
    exact (mul_ne_zero_iff.mp hd).1
  unfold ginibreCenteredMicroscopicTrace
  dsimp only
  refine (continuous_const.mul (continuous_finsetSum _ (fun i _ ↦ ?_))).sub continuous_const
  apply Continuous.sub
  · unfold ginibreRingRadialShift
    exact (((continuous_const.matrix_mul (hL' i)).matrix_mul continuous_const).matrix_mul
      (hy i).matrix_conjTranspose).matrix_trace
  · exact (continuous_const_smul (‖a‖^2:ℝ)).comp (hΓ' i).matrix_trace

private theorem ginibre_exists_continuous_complex_extension
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (f : X → ℂ) (hf : ContinuousOn f K) :
    ∃ F : X → ℂ, Continuous F ∧ ∀ x∈K, F x=f x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f₀ : C(K,ℂ) := ⟨fun x ↦ f x,continuousOn_iff_continuous_domRestrict.mp hf⟩
  let g := BoundedContinuousFunction.mkOfCompact
    (⟨fun x ↦ (f₀ x).re,Complex.continuous_re.comp f₀.continuous⟩ : C(K,ℝ))
  let h := BoundedContinuousFunction.mkOfCompact
    (⟨fun x ↦ (f₀ x).im,Complex.continuous_im.comp f₀.continuous⟩ : C(K,ℝ))
  obtain ⟨g₀,_,hG⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed g hK.isClosed
  obtain ⟨H,_,hH⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed h hK.isClosed
  let F (x : X) := (g₀ x:ℂ)+Complex.I*(H x:ℂ)
  refine ⟨F,(Complex.continuous_ofReal.comp g₀.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp H.continuous)),?_⟩
  intro x hx
  have hg : g₀ x=(f x).re := congrArg (fun g : K →ᵇ ℝ ↦ g ⟨x,hx⟩) hG
  have hh : H x=(f x).im := congrArg (fun g : K →ᵇ ℝ ↦ g ⟨x,hx⟩) hH
  rw [show F x=(g₀ x:ℂ)+Complex.I*(H x:ℂ) from rfl,hg,hh,mul_comm]
  exact Complex.re_add_im _

set_option maxHeartbeats 3500000 in
theorem exists_ginibreMicroscopicJointChartMark (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, 3≤l+1 → ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ R : ℝ, 0<R → R≤δ → ∀ (a : ℂ) (v : Fin k → ℂ) (W : ℝ),
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let E := @ginibreProductExponential k (Fin (l+1)) _
      ∃ mark : ComplexUnitary (Fin k) × (Fin (l+1) → ComplexUnitary (Fin k)) → ℂ,
        Continuous mark ∧ ∀ (U₀ : ComplexUnitary (Fin k)), ∀ x∈S, ginibreOrderedFinProduct (E x)=1 →
          mark (U₀,E x)=Complex.exp (ginibreCenteredMicroscopicTrace a v W (ginibreClosedHeightReadout U₀ (E x))) := by
  obtain ⟨δ,C,hδ,hC,hInv⟩ := exists_norm_ginibreAngularInverse_sub_linear_le (k:=k) hk
  obtain ⟨r,hr,hChart⟩ := exists_ginibreCyclicHeatChartCover k hk hq₀ hq₁
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro l hl q hq R hR hRδ a v W S E
  obtain ⟨hS,_,_,_⟩ := hChart l q hq R hR (hRδ.trans (min_le_right _ _))
  let K : Set (Fin (l+1) → ComplexUnitary (Fin k)) := E '' S ∩ {x | ginibreOrderedFinProduct x=1}
  have hK : IsCompact K :=
    (hS.image continuous_ginibreProductExponential).inter_right
      (isClosed_eq (continuous_ginibreOrderedFinProduct (l+1)) continuous_const)
  let J := (univ : Set (ComplexUnitary (Fin k))) ×ˢ K
  have hJ : IsCompact J := isCompact_univ.prod hK
  let Y (x : J) := ginibreClosedHeightReadout x.val.1 x.val.2
  have hY : Continuous Y := (continuous_ginibreClosedHeightReadout l).comp continuous_subtype_val
  have hI (x : J) (i : Fin (l+1)) : IsUnit (ginibreRingRadialAngularFactor (Y x) i).det := by
    obtain ⟨y,hy,he⟩ := x.property.2.1
    let ξ := ginibreCyclicCoordinateMatrix (k:=k) y
    have hHerm (j : Fin (l+1)) : (ξ j).IsHermitian := by
      unfold ξ ginibreCyclicCoordinateMatrix
      rw [ginibreHermitianCoordinateMap_apply]
      exact isHermitian_ginibreHermitianRealCoordinates _
    have hExp (j : Fin (l+1)) :
        x.val.2 j=ginibreHermitianExponential (ξ j) (hHerm j) := by
      rw [← he]
      rfl
    have hRot (j : Fin (l+1)) :
        Y x (finRotate (l+1) j)=Y x j*ginibreHermitianExponential (ξ j) (hHerm j) := by
      have h := ginibreClosedHeightReadout_rotate x.val.1 x.val.2 x.property.2.2 j
      rwa [hExp j] at h
    rw [ginibreRingRadialAngularFactor_eq_exponentialDeviation hl (Y x) ξ hHerm hRot i]
    exact (hInv _ _ R hR.le (hRδ.trans (min_le_left _ _)) (hy _) (hy _)).1
  let f (x : ComplexUnitary (Fin k) × (Fin (l+1) → ComplexUnitary (Fin k))) :=
    Complex.exp (ginibreCenteredMicroscopicTrace a v W (ginibreClosedHeightReadout x.1 x.2))
  have hf : ContinuousOn f J := continuousOn_iff_continuous_domRestrict.mpr
    (Complex.continuous_exp.comp (continuous_ginibreCenteredMicroscopicTrace_comp a v W Y hY hI))
  obtain ⟨F,hF,hEq⟩ := ginibre_exists_continuous_complex_extension hJ f hf
  exact ⟨F,hF,fun U₀ y hy hProd ↦ hEq (U₀,E y) ⟨mem_univ _,⟨⟨y,hy,rfl⟩,hProd⟩⟩⟩


set_option maxHeartbeats 3500000 in
theorem exists_ginibreMicroscopicChartMark (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, 3≤l+1 → ∀ q ∈ Icc (0:ℝ) qMax,
      ∀ R : ℝ, 0<R → R≤δ → ∀ (a : ℂ) (v : Fin k → ℂ) (W : ℝ)
        (U₀ : ComplexUnitary (Fin k)),
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let E := @ginibreProductExponential k (Fin (l+1)) _
      ∃ mark : (Fin (l+1) → ComplexUnitary (Fin k)) → ℂ,
        Continuous mark ∧ ∀ x∈S, ginibreOrderedFinProduct (E x)=1 →
          mark (E x)=Complex.exp (ginibreCenteredMicroscopicTrace a v W (ginibreClosedHeightReadout U₀ (E x))) := by
  obtain ⟨δ,hδ,h⟩ := exists_ginibreMicroscopicJointChartMark k hk hq₀ hq₁
  refine ⟨δ,hδ,?_⟩
  intro l hl q hq R hR hRδ a v W U₀ S E
  obtain ⟨mark,hmark,hOn⟩ := h l hl q hq R hR hRδ a v W
  exact ⟨fun x ↦ mark (U₀,x),hmark.comp (continuous_const.prodMk continuous_id),hOn U₀⟩

end NHBandPoisson
