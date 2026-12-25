module

public import NHBandPoisson.CrossoverRankOneExactPhysicalCompression
public import NHBandPoisson.CrossoverRankOneRadialNormalization

/-! All ordinary radials of the regular physical site determinant
integrate exactly into the finite mean field and ordinary product. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => ((X × Fin l) ⊕ X)
local notation "Prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOnePhysicalRegularRadialIntegral (k : ℕ) (a : ℂ) (b y : J → ℝ)
    (Q₀ : Matrix A (X × Fin l) ℂ) : ℂ :=
  let I : Finset J := Finset.univ
  let W := (k+1:ℝ)
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  ∫ x : I → ℝ, (∏ i : I, (((‖a‖^2:ℝ):ℂ)+T i.val*(x i:ℂ))^k)*
    crossoverRankOneSiteDeterminant b y a Q₀
      (crossoverRankOneReplaceRadials I (fun i ↦ (x i:ℂ)) 0) ∂Measure.pi (fun _ ↦ expMeasure W)

set_option maxHeartbeats 1800000 in
theorem crossoverRankOnePhysicalRegularRadialIntegral_eq_of_unitary
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ))
    (Q₀ : Matrix A (X × Fin l) ℂ)
    (hQ₀ : Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
      ∀ (k : ℕ) (a : ℂ), ‖a‖^2<1 →
        (∀ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖a‖^2:ℝ):ℂ)
          (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0) →
        let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
        IsUnit D.det →
        crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀ =
          crossoverRankOneOrdinaryRadialProduct k (‖a‖^2) y*
          (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)*
            (D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det)*crossoverRankOnePhysicalNormalFactor a b y D := by
  obtain ⟨P₀,Q₁,H⟩ := exists_crossoverRankOneSiteDeterminant_eq_canonical_border_of_unitary b y m hy Q₀ hQ₀
  intro k a ha hRad D hD
  let I : Finset J := Finset.univ
  let q := ‖a‖^2
  let W := (k+1:ℝ)
  let ν := Measure.pi (fun _ : I ↦ expMeasure W)
  let T (i : J) := crossoverRankOneAngularFactor (y (Prev i)) (y i)
  let S (x : I → ℝ) := crossoverRankOneReplaceRadials I (fun i ↦ (x i:ℂ)) 0
  let w (x : I → ℝ) := ∏ i : I, ((q:ℂ)+T i.val*(x i:ℂ))^k
  let C := ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)
  let E (r : J → ℂ) := (crossoverRankOneLocalBorder b y r a P₀ Q₁).det
  let U := crossoverRankOneOrdinaryRadialProduct k q y
  let M := crossoverRankOneFiniteRegularMean k a y
  have hS (x : I → ℝ) : crossoverRankOneSiteDeterminant b y a Q₀ (S x)=C*E (S x) :=
    ((H (S x) a).2).trans (congrArg (C*·) (H (S x) a).1.symm)
  have hInt := integral_crossoverRankOneLocalBorder_regularRadials_rate_eq_mean b y a P₀ Q₁
    I 0 k W q T (by unfold W; positivity) (fun i _ ↦ hRad i)
  have hU : (∏ i : I, crossoverRankOneRadialMoment k 0 W (q:ℂ) (T i.val))=U := by
    exact Finset.prod_coe_sort (s:=Finset.univ) (fun i : J ↦ crossoverRankOneRadialMoment k 0 W (q:ℂ) (T i))
  have hM : crossoverRankOneReplaceRadials I (fun i ↦ crossoverRankOneRadialMoment k 1 W (q:ℂ) (T i.val)/
      crossoverRankOneRadialMoment k 0 W (q:ℂ) (T i.val)) 0=M := by
    funext i
    have hi : i∈I := Finset.mem_univ _
    rw [crossoverRankOneReplaceRadials,dite_eq_left hi]
    unfold M crossoverRankOneFiniteRegularMean q
    rw [Complex.normSq_eq_norm_sq]
  rw [hU,hM] at hInt
  have hCal := crossoverRankOneCanonicalBorder_det a ha b y D hD
  have hEq : C*E M=(ginibreTangentFourierDeterminant l q:ℂ)*
      (D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det)*crossoverRankOnePhysicalNormalFactor a b y D := by
    unfold E
    rw [(H M a).1]
    exact hCal
  change (∫ x : I → ℝ, w x*crossoverRankOneSiteDeterminant b y a Q₀ (S x) ∂ν)=_
  simp_rw [hS,mul_left_comm (w _) C]
  rw [integral_const_mul]
  change C*(∫ x : I → ℝ, w x*E (S x) ∂ν)=_
  rw [show (∫ x : I → ℝ, w x*E (S x) ∂ν)=U*E M from hInt,
    mul_left_comm C U,hEq]
  unfold U q
  ring

theorem exists_crossoverRankOnePhysicalRegularRadialIntegral_eq
    (b y : J → ℝ) (m : ℤ) (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) :
    ∃ Q₀ : Matrix A (X × Fin l) ℂ,
      Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ ∧
      ∀ (k : ℕ) (a : ℂ), ‖a‖^2<1 →
        (∀ i, crossoverRankOneRadialMoment k 0 (k+1:ℝ) ((‖a‖^2:ℝ):ℂ)
          (crossoverRankOneAngularFactor (y (Prev i)) (y i))≠0) →
        let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
        IsUnit D.det →
        crossoverRankOnePhysicalRegularRadialIntegral k a b y Q₀ =
          crossoverRankOneOrdinaryRadialProduct k (‖a‖^2) y*
          (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)*
            (D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det)*crossoverRankOnePhysicalNormalFactor a b y D := by
  obtain ⟨Q₀,_,hQ₀,_⟩ := exists_crossoverRankOnePhysicalCycleNormalComplements b
  exact ⟨Q₀,hQ₀,crossoverRankOnePhysicalRegularRadialIntegral_eq_of_unitary b y m hy Q₀ hQ₀⟩

end NHBandPoisson
