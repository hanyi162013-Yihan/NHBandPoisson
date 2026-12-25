module

public import NHBandPoisson.GinibreProductExponentialOpenChart
public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreAngularHeatCutoff

/-! The retained heat-energy set lies in the interior of the target
angular chart. Its inverse stays in the interior of the source chart. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

theorem ginibreCyclicCoordinateTransfer_encode {k l : ℕ} (p : Fin (l+1) ≃ Fin (l+1))
    (β₀ β₁ : ℝ) (x : Fin (l+1) → M[k]) (hx : ∀ i, (x i).IsHermitian) :
    ginibreCyclicCoordinateTransfer p β₀ β₁ (ginibreCyclicCoordinateEncode x)=
      ginibreCyclicCoordinateEncode (ginibreCyclicIncrementTransfer p β₀ β₁ x) := by
  funext i
  change ginibreHermitianCoordinateReadout k
    (ginibreHermitianLogProduct (β₀ • ginibreCyclicCoordinateMatrix (ginibreCyclicCoordinateEncode x) (p i.1))
      (β₁ • ginibreCyclicCoordinateMatrix (ginibreCyclicCoordinateEncode x) i.1)) i.2 =
    ginibreHermitianCoordinateReadout k (ginibreHermitianLogProduct (β₀ • x (p i.1)) (β₁ • x i.1)) i.2
  rw [ginibreCyclicCoordinateMatrix_encode _ hx,ginibreCyclicCoordinateMatrix_encode _ hx]

theorem ginibreProductExponential_encode_of_exp {k l : ℕ} (x : Fin (l+1) → M[k])
    (hx : ∀ i, (x i).IsHermitian) (u : Fin (l+1) → G[k])
    (hu : ∀ i, (u i).val=ginibreMatrixExponential (Complex.I • x i)) :
    ginibreProductExponential (ginibreCyclicCoordinateEncode x)=u := by
  funext i
  apply Subtype.ext
  change (ginibreHermitianCoordinateExp (ginibreAngularCoordinateSlice k i
    (ginibreCyclicCoordinateEncode x))).val=(u i).val
  rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply,hu i]
  change ginibreMatrixExponential (Complex.I •
    ginibreCyclicCoordinateMatrix (ginibreCyclicCoordinateEncode x) i)=_
  rw [ginibreCyclicCoordinateMatrix_encode _ hx]

theorem ginibreCyclicAngularLinearJacobian_pos (k l : ℕ) {q : ℝ}
    (hq₀ : 0≤q) (hq₁ : q<1) :
    let β₀ := ginibreAngularIncrementWeight q
    let β₁ := 1-β₀
    0<(β₁^(l+1)-(-β₀)^(l+1))^(k*k) := by
  intro β₀ β₁
  obtain ⟨hβ,hA⟩ := ginibreAngularIncrementWeight_contracts q hq₀ hq₁
  change 1/2≤β₁ at hβ
  change |(-β₀)/β₁|<1 at hA
  have hPos : 0<β₁ := (by norm_num : 0<(1/2:ℝ)).trans_le hβ
  rw [abs_div,abs_of_pos hPos,div_lt_one hPos] at hA
  have hBase : (-β₀)^(l+1)<β₁^(l+1) := by
    calc
      _ ≤ |(-β₀)^(l+1)| := le_abs_self _
      _ = |-β₀|^(l+1) := abs_pow _ _
      _ < _ := pow_lt_pow_left₀ hA (abs_nonneg _) (by omega)
  exact pow_pos (sub_pos.mpr hBase) _

set_option maxHeartbeats 3300000 in
theorem exists_ginibreCyclicHeatChartCover (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ R : ℝ, 0<R ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax, ∀ r : ℝ, 0<r → r≤R →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r
      IsCompact S ∧ InjOn E S ∧ InjOn (E ∘ T) S ∧
      ∀ ε : ℝ, ∀ ζ : G[k] → M[k], (∀ v, (ζ v).IsHermitian) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      ∀ ξ : (Fin (l+1) → G[k]) → (Fin (l+1) → M[k]),
      (∀ u i, (ξ u i).IsHermitian ∧ ‖ξ u i‖≤r/2) →
      (∀ u, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ u)=ζ ∘ u) →
      let B : Set (Fin (l+1) → G[k]) := {u | ∀ i, ginibreAngularStepEnergy (u i)<ε}
      let X (u : Fin (l+1) → G[k]) := ginibreCyclicCoordinateEncode (ξ u)
      (∀ u, X u∈S) ∧ (∀ u∈B, E (T (X u))=u) ∧ B⊆interior (E '' (T '' S)) ∧
      (∀ x∈S, E (T x)∈B → x=X (E (T x)) ∧ E x∈interior (E '' S)) := by
  obtain ⟨a,ha,hChart⟩ := exists_ginibreProductExponential_open_chart k
  obtain ⟨R,hR,hReg⟩ := exists_ginibreCyclicCoordinateTransfer_regular hk hq₀ hq₁ ha
  refine ⟨R,hR,?_⟩
  intro l q hq r hr hrR p β₀ β₁ T E S
  let D := ginibreProductExponentialBox (k:=k) (J:=Fin (l+1)) a
  obtain ⟨hE,_,_,hOpen⟩ := hChart (l+1)
  obtain ⟨hT,_,hS,hTS⟩ := hReg l q hq
  have hS' : S ⊆ ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R :=
    fun x hx i ↦ (hx i).trans hrR
  have hSD : S⊆D := hS'.trans hS
  have hET : InjOn (E ∘ T) S := by
    intro x hx y hy hEq
    exact hT (hS' hx) (hS' hy) (hE (hTS ⟨x,hS' hx,rfl⟩) (hTS ⟨y,hS' hy,rfl⟩) hEq)
  refine ⟨isCompact_ginibreCyclicTransferDomain_of_subset ha hSD,hE.mono hSD,hET,?_⟩
  intro ε ζ hζ hExp ξ hξ hTrans B X
  have hX (u : Fin (l+1) → G[k]) (i : Fin (l+1)) :
      ginibreCyclicCoordinateMatrix (X u) i=ξ u i :=
    ginibreCyclicCoordinateMatrix_encode _ (fun i ↦ (hξ u i).1) i
  have hHalf : r/2<r := by linarith
  have hXS (u : Fin (l+1) → G[k]) : X u∈S := by
    intro i
    rw [hX]
    exact (hξ u i).2.trans hHalf.le
  have hRound (u : Fin (l+1) → G[k]) (hu : u∈B) : E (T (X u))=u := by
    change E (ginibreCyclicCoordinateTransfer p β₀ β₁ (ginibreCyclicCoordinateEncode (ξ u)))=u
    rw [ginibreCyclicCoordinateTransfer_encode _ _ _ _ (fun i ↦ (hξ u i).1),hTrans u]
    change ginibreProductExponential (ginibreCyclicCoordinateEncode (ζ ∘ u))=u
    have hu' (i : Fin (l+1)) : ginibreAngularStepEnergy (u i)<ε := hu i
    exact ginibreProductExponential_encode_of_exp (ζ ∘ u) (fun i ↦ hζ (u i)) u
      (fun i ↦ (hExp (u i) (hu' i)).symm)
  have hB : IsOpen B := by
    have he : B=⋂ i : Fin (l+1), (fun u : Fin (l+1) → G[k] ↦ ginibreAngularStepEnergy (u i)) ⁻¹'
        Iio ε := by ext u; simp [B]
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
      (continuous_ginibreAngularStepEnergy.comp (continuous_apply i))
  have hBI : B⊆interior (E '' (T '' S)) :=
    interior_maximal (fun u hu ↦ ⟨T (X u),⟨X u,hXS u,rfl⟩,hRound u hu⟩) hB
  let O : Set V[k,l] := {x | ∀ i, ‖ginibreCyclicCoordinateMatrix x i‖<r}
  have hO : IsOpen O := by
    have he : O=⋂ i : Fin (l+1), (fun x : V[k,l] ↦ ‖ginibreCyclicCoordinateMatrix x i‖) ⁻¹' Iio r := by
      ext x
      simp [O]
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
      (((ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous).norm)
  have hOS : O⊆S := fun x hx i ↦ (hx i).le
  have hEO := hOpen O hO (hOS.trans hSD)
  have hOI := interior_maximal (Set.image_mono (f:=E) hOS) hEO
  refine ⟨hXS,hRound,hBI,?_⟩
  intro x hx hu
  let u := E (T x)
  have he : x=X u := hET hx (hXS u) (hRound u hu).symm
  refine ⟨he,hOI ⟨x,?_,rfl⟩⟩
  rw [he]
  intro i
  rw [hX]
  exact (hξ u i).2.trans_lt hHalf

end NHBandPoisson
