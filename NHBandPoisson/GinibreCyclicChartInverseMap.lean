module

public import NHBandPoisson.GinibreCyclicTransferHomeomorph
public import NHBandPoisson.GinibreCyclicIncrementChart

/-! The uniform small target chart lies in the image of the
continuous angular transfer. Its inverse retains the two memory bounds. -/

@[expose] public noncomputable section

open Set Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

def ginibreCyclicCoordinateEncode {k l : ℕ} (ξ : Fin (l+1) → M[k]) : V[k,l] :=
  fun i ↦ ginibreHermitianCoordinateReadout k (ξ i.1) i.2

theorem continuous_ginibreCyclicCoordinateEncode (k l : ℕ) :
    Continuous (ginibreCyclicCoordinateEncode (k:=k) (l:=l)) := by
  refine continuous_pi fun i ↦ ?_
  exact (continuous_apply i.2).comp
    ((ginibreHermitianCoordinateReadout k).continuous.comp (continuous_apply i.1))

theorem ginibreCyclicCoordinateMatrix_encode {k l : ℕ} (ξ : Fin (l+1) → M[k])
    (hξ : ∀ i, (ξ i).IsHermitian) (i : Fin (l+1)) :
    ginibreCyclicCoordinateMatrix (ginibreCyclicCoordinateEncode ξ) i=ξ i := by
  change ginibreHermitianCoordinateMap k (ginibreHermitianCoordinateReadout k (ξ i))=ξ i
  exact ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hξ i)

theorem ginibreGeometricMemory_le_const {J : Type*} [Fintype J] (p : J → J) {b s : ℝ}
    (hb : 0≤b) (hb₁ : b<1) (v : J → ℝ) (hv : ∀ i, 0≤v i)
    (hSup : ∀ i, v i≤s) (i : J) :
    ginibreGeometricMemory p b v i≤s/(1-b) := by
  unfold ginibreGeometricMemory
  calc
    _ ≤ ∑' n : ℕ, b^n*s := (summable_ginibreGeometricMemory p hb hb₁ v hv i).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hSup _) (pow_nonneg hb _))
      ((summable_geometric_of_lt_one hb hb₁).mul_right s)
    _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one hb hb₁,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 1500000 in
theorem exists_ginibreCyclicChartInverseMap (k : ℕ) (hk : 0<k)
    {qMax R : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hR : 0<R) :
    ∃ r s b C : ℝ, 0<r ∧ r≤R ∧ 0<s ∧ 0<b ∧ b<1 ∧ 0<C ∧
      ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) prev β₀ β₁
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r
      let B : Set (Fin (l+1) → M[k]) := {ζ | ∀ j, (ζ j).IsHermitian ∧ ‖ζ j‖≤s}
      ∃ X : B → V[k,l], Continuous X ∧ ∀ ζ : B,
        let ξ := ginibreCyclicCoordinateMatrix (X ζ)
        X ζ ∈ S ∧ T (X ζ)=ginibreCyclicCoordinateEncode ζ.val ∧
        (∀ i, (ξ i).IsHermitian) ∧
        ginibreCyclicIncrementTransfer prev β₀ β₁ ξ=ζ.val ∧
        (∀ i, ‖ξ i‖≤C*ginibreGeometricMemory prev b (fun j ↦ ‖ζ.val j‖) i) ∧
        (∀ i, ‖ξ i-ginibreCyclicLinearFilterInverse prev β₀ β₁ (l+1) ζ.val i‖≤
          C*ginibreGeometricMemory prev b (fun j ↦ ‖ζ.val j‖^2) i) := by
  obtain ⟨r₀,hr₀,hHomeo⟩ := exists_ginibreCyclicTransferHomeomorph k hk hq₀ hq₁
  obtain ⟨_,s₀,b,C,_,hs₀,hb,hb₁,hC,hChart⟩ :=
    exists_ginibreCyclicIncrementChart (k:=k) hk hq₀ hq₁
  let r := min r₀ R
  let s := min s₀ (r*(1-b)/(2*C))
  have hr : 0<r := lt_min hr₀ hR
  have hs : 0<s := lt_min hs₀ (by positivity)
  have hSmall : C*(s/(1-b))≤r := by
    have h := (le_div_iff₀ (show 0<2*C by positivity)).mp
      (show s≤r*(1-b)/(2*C) from min_le_right _ _)
    have hb' : 0<1-b := sub_pos.mpr hb₁
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hb').mpr
    nlinarith [mul_nonneg hr.le hb'.le]
  refine ⟨r,s,b,C,hr,min_le_right _ _,hs,hb,hb₁,hC,?_⟩
  intro l q hq prev β₀ β₁ T S B
  obtain ⟨e,hE⟩ := hHomeo l q hq r (min_le_left _ _)
  have hRound (ζ : B) : ∃ x : S,
      let ξ := ginibreCyclicCoordinateMatrix x.val
      T x.val=ginibreCyclicCoordinateEncode ζ.val ∧
      (∀ i, (ξ i).IsHermitian) ∧ ginibreCyclicIncrementTransfer prev β₀ β₁ ξ=ζ.val ∧
      (∀ i, ‖ξ i‖≤C*ginibreGeometricMemory prev b (fun j ↦ ‖ζ.val j‖) i) ∧
      (∀ i, ‖ξ i-ginibreCyclicLinearFilterInverse prev β₀ β₁ (l+1) ζ.val i‖≤
          C*ginibreGeometricMemory prev b (fun j ↦ ‖ζ.val j‖^2) i) := by
    have hζ (i : Fin (l+1)) : (ζ.val i).IsHermitian ∧ ‖ζ.val i‖≤s := ζ.property i
    obtain ⟨ξ,_,hξ,hTransfer,_,_,hMem,hDif⟩ := hChart l q hq ζ.val
      (fun i ↦ ⟨(hζ i).1,(hζ i).2.trans (min_le_left _ _)⟩)
    let x := ginibreCyclicCoordinateEncode ξ
    have hx (i : Fin (l+1)) : ginibreCyclicCoordinateMatrix x i=ξ i :=
      ginibreCyclicCoordinateMatrix_encode ξ hξ i
    have hxS : x∈S := by
      intro i
      rw [hx]
      exact (hMem i).trans ((mul_le_mul_of_nonneg_left
        (ginibreGeometricMemory_le_const prev hb.le hb₁ (fun j ↦ ‖ζ.val j‖)
          (fun _ ↦ norm_nonneg _) (fun j ↦ (hζ j).2) i) hC.le).trans hSmall)
    have hxT : T x=ginibreCyclicCoordinateEncode ζ.val := by
      funext i
      change ginibreHermitianCoordinateReadout k
        (ginibreHermitianLogProduct (β₀ • ginibreCyclicCoordinateMatrix x (prev i.1))
          (β₁ • ginibreCyclicCoordinateMatrix x i.1)) i.2 =
        ginibreHermitianCoordinateReadout k (ζ.val i.1) i.2
      rw [hx,hx]
      apply congrArg (fun A : M[k] ↦ ginibreHermitianCoordinateReadout k A i.2)
      exact congrFun hTransfer i.1
    have hEq : ginibreCyclicCoordinateMatrix x=ξ := funext hx
    refine ⟨⟨x,hxS⟩,?_⟩
    dsimp only
    rw [hEq]
    exact ⟨hxT,hξ,hTransfer,hMem,hDif⟩
  have hIm (ζ : B) : ginibreCyclicCoordinateEncode ζ.val ∈ T '' S := by
    obtain ⟨x,hx,_⟩ := hRound ζ
    exact ⟨x.val,x.property,hx⟩
  let g (ζ : B) : T '' S := ⟨ginibreCyclicCoordinateEncode ζ.val,hIm ζ⟩
  let X (ζ : B) := (e.symm (g ζ)).val
  have hg : Continuous g :=
    ((continuous_ginibreCyclicCoordinateEncode k l).comp continuous_subtype_val).subtype_mk hIm
  refine ⟨X,continuous_subtype_val.comp (e.symm.continuous.comp hg),fun ζ ↦ ?_⟩
  obtain ⟨x,hx,hξ,hTrans,hMem,hDif⟩ := hRound ζ
  have he : e x=g ζ := Subtype.ext ((hE x).trans hx)
  have hh : X ζ=x.val := by unfold X; rw [← he,e.symm_apply_apply]
  rw [hh]
  exact ⟨x.property,hx,hξ,hTrans,hMem,hDif⟩

end NHBandPoisson
