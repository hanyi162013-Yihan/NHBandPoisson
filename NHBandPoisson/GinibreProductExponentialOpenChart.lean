module

public import NHBandPoisson.GinibreProductHaarChart
public import NHBandPoisson.GinibreClippedUnitaryLog

/-! The local product exponential chart is open, with a continuous
inverse given by the Hermitian logarithm in each coordinate. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "V" => (Fin k × Fin k → ℝ)

def ginibreHermitianCoordinateLog (u : U) : V :=
  ginibreHermitianCoordinateReadout k (ginibreHermitianLogNear u.val)

def ginibreProductExponentialLog {J : Type*} (u : J → U) : J × (Fin k × Fin k) → ℝ :=
  fun p ↦ ginibreHermitianCoordinateLog (u p.1) p.2

set_option maxHeartbeats 6500000 in
theorem exists_ginibreHermitianCoordinateExp_open_chart (k₀ : ℕ) :
    ∃ (r : ℝ) (A : Set (ComplexUnitary (Fin k₀))), 0<r ∧ IsOpen A ∧ (1:ComplexUnitary (Fin k₀))∈A ∧
      ContinuousOn (@ginibreHermitianCoordinateLog k₀) A ∧
      MapsTo (@ginibreHermitianCoordinateExp k₀) (Metric.ball 0 r) A ∧
      LeftInvOn (@ginibreHermitianCoordinateLog k₀) (@ginibreHermitianCoordinateExp k₀) (Metric.ball 0 r) ∧
      RightInvOn (@ginibreHermitianCoordinateLog k₀) (@ginibreHermitianCoordinateExp k₀) A := by
  let E := @ginibreHermitianCoordinateExp k₀
  let L := @ginibreHermitianCoordinateLog k₀
  let M₀ := Matrix (Fin k₀) (Fin k₀) ℂ
  obtain ⟨δ,hδ,hLog⟩ := ginibreHermitianLog_on_ball (k:=k₀)
  let A := (Subtype.val : ComplexUnitary (Fin k₀) → M₀) ⁻¹' Metric.ball (1:M₀) δ
  have hA : IsOpen A := Metric.isOpen_ball.preimage continuous_subtype_val
  have h1 : (1:ComplexUnitary (Fin k₀))∈A := by
    change (1:M₀)∈Metric.ball (1:M₀) δ
    exact Metric.mem_ball_self hδ
  have hC : Continuous E := continuous_ginibreHermitianCoordinateExp
  have hNear : ∀ᶠ x in 𝓝 (0:Fin k₀ × Fin k₀ → ℝ), E x∈A := by
    have hT : Tendsto E (𝓝 0) (𝓝 1) := by
      rw [← ginibreHermitianCoordinateExp_zero (k:=k₀)]
      exact hC.continuousAt
    exact hT.eventually (hA.mem_nhds h1)
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hNear.and (eventually_ginibreHermitianCoordinateExp_leftInverse (k:=k₀)))
  refine ⟨r,A,hr,hA,h1,?_,fun x hx ↦ (hBall x hx).1,fun x hx ↦ (hBall x hx).2,?_⟩
  · intro u hu
    have hRead : Continuous (fun X : M₀ ↦ ginibreHermitianCoordinateReadout k₀ ((-Complex.I) • X)) :=
      (ginibreHermitianCoordinateReadout k₀).continuous.comp (continuous_const_smul _)
    have hCl : ContinuousAt (fun u : ComplexUnitary (Fin k₀) ↦ ginibreMatrixLogNear u.val) u :=
      (hLog u.val hu).1.comp continuous_subtype_val.continuousAt
    have h : ContinuousAt L u := hRead.continuousAt.comp hCl
    exact h.continuousWithinAt
  · intro u hu
    have hHerm := (hLog u.val hu).2.2.1 u.property
    apply Subtype.ext
    change (E (L u)).val=u.val
    rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply]
    change ginibreMatrixExponential (Complex.I •
      ginibreHermitianCoordinateMap k₀ (ginibreHermitianCoordinateReadout k₀
        (ginibreHermitianLogNear u.val)))=u.val
    rw [ginibreHermitianCoordinateMap_readout_of_isHermitian _ hHerm,ginibre_I_smul_hermitianLogNear]
    exact (hLog u.val hu).2.2.2

set_option maxHeartbeats 6500000 in
theorem exists_ginibreProductExponential_open_chart (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ l : ℕ,
      let E := @ginibreProductExponential k₀ (Fin l) _
      let D := ginibreProductExponentialBox (k:=k₀) (J:=Fin l) r
      let L := @ginibreProductExponentialLog k₀ (Fin l)
      InjOn E D ∧ LeftInvOn L E D ∧ ContinuousOn L (E '' D) ∧
      ∀ O : Set (Fin l × (Fin k₀ × Fin k₀) → ℝ), IsOpen O → O⊆D → IsOpen (E '' O) := by
  obtain ⟨r,A,hr,hA,_,hCont,hMap,hLeft,hRight⟩ := exists_ginibreHermitianCoordinateExp_open_chart k₀
  refine ⟨r,hr,fun l ↦ ?_⟩
  intro E D L
  let U₀ := ComplexUnitary (Fin k₀)
  let B : Set (Fin l → U₀) := {u | ∀ i, u i∈A}
  have hB : IsOpen B := by
    change IsOpen {u : Fin l → U₀ | ∀ i, u i∈A}
    rw [show {u : Fin l → U₀ | ∀ i, u i∈A} =
      ⋂ i : Fin l, (fun u : Fin l → U₀ ↦ u i) ⁻¹' A by ext u; simp]
    exact isOpen_iInter_of_finite fun i ↦ hA.preimage (continuous_apply i)
  have hEL : MapsTo E D B := fun x hx i ↦ hMap (hx i)
  have hLE : LeftInvOn L E D := by
    intro x hx
    funext p
    exact congrFun (hLeft (hx p.1)) p.2
  have hER : RightInvOn L E B := by
    intro u hu
    funext i
    change ginibreHermitianCoordinateExp (ginibreHermitianCoordinateLog (u i))=u i
    exact hRight.eq (hu i)
  have hL : ContinuousOn L B := by
    refine continuousOn_pi.mpr fun p ↦ ?_
    exact (continuous_apply p.2).comp_continuousOn
      (hCont.comp (continuous_apply p.1).continuousOn (fun u hu ↦ hu p.1))
  refine ⟨hLE.injOn,hLE,hL.mono hEL.image_subset,fun O hO hSub ↦ ?_⟩
  have hEq : E '' O=B ∩ L ⁻¹' O := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hEL (hSub hx),by simpa only [mem_preimage,hLE (hSub hx)] using hx⟩
    · rintro ⟨hu,huL⟩
      exact ⟨L u,huL,hER hu⟩
  rw [hEq]
  exact hL.isOpen_inter_preimage hB hO

end NHBandPoisson
