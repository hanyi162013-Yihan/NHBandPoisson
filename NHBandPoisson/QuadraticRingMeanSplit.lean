module

public import NHBandPoisson.QuadraticRingPrefixCovariance
public import NHBandPoisson.QuadraticRingEnergyRemainder
public import NHBandPoisson.IncrementMeasure

/-! Splitting off the common mean separates the ambient Gaussian
energy into the increment hyperplane and one scalar coordinate. -/

@[expose] public noncomputable section

open Function MeasureTheory WithLp
open scoped BigOperators Matrix

namespace NHBandPoisson

def addRingMeanLinearMap (k : ℕ) :
    RingIncrements (k+1) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (k+1)) where
  toFun p := WithLp.toLp 2 (fun i ↦ p.1.val i+p.2)
  map_add' p r := by
    ext i
    change (p.1.val i+r.1.val i)+(p.2+r.2) = (p.1.val i+p.2)+(r.1.val i+r.2)
    ring
  map_smul' c p := by
    ext i
    change c*p.1.val i+c*p.2 = c*(p.1.val i+p.2)
    ring

theorem addRingMeanLinearMap_bijective (k : ℕ) : Bijective (addRingMeanLinearMap k) := by
  refine ⟨?_,?_⟩
  · intro p r h
    have he (i : Fin (k+1)) : p.1.val i+p.2 = r.1.val i+r.2 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin (k+1)) ↦ x i) h
    have hSum : (∑ i : Fin (k+1), (p.1.val i+p.2)) =
        ∑ i : Fin (k+1), (r.1.val i+r.2) := Finset.sum_congr rfl (fun i _ ↦ he i)
    have hP : (∑ i, p.1.val i) = 0 := p.1.property
    have hR : (∑ i, r.1.val i) = 0 := r.1.property
    simp only [Finset.sum_add_distrib,hP,hR,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
    have hp : p.2 = r.2 :=
      (mul_left_cancel₀ (show ((k+1:ℕ):ℝ) ≠ 0 by positivity) hSum)
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) hp
    exact add_right_cancel (by simpa only [hp] using he i)
  · intro x
    let v : RingIncrements (k+1) := ⟨quadraticRingCenteredIncrement x,
      sum_quadraticRingCenteredIncrement x⟩
    let m := (∑ i, x i)/((k+1:ℕ):ℝ)
    refine ⟨(v,m),?_⟩
    ext i
    change x i-m+m = x i
    ring

def addRingMeanEquiv (k : ℕ) :
    (RingIncrements (k+1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k+1)) :=
  (LinearEquiv.ofBijective (addRingMeanLinearMap k) (addRingMeanLinearMap_bijective k)).toContinuousLinearEquiv

theorem addRingMeanEquiv_apply (k : ℕ) (p : RingIncrements (k+1) × ℝ) (i : Fin (k+1)) :
    addRingMeanEquiv k p i = p.1.val i+p.2 := rfl

theorem addRingMeanEquiv_symm_fst (k : ℕ) (x : EuclideanSpace ℝ (Fin (k+1))) :
    ((addRingMeanEquiv k).symm x).1 =
      ⟨quadraticRingCenteredIncrement x,sum_quadraticRingCenteredIncrement x⟩ := by
  let e := addRingMeanEquiv k
  let v : RingIncrements (k+1) := ⟨quadraticRingCenteredIncrement x,
    sum_quadraticRingCenteredIncrement x⟩
  let m := (∑ i, x i)/((k+1:ℕ):ℝ)
  have h : e.symm x = (v,m) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    change x i = x i-m+m
    ring
  exact congrArg Prod.fst h

theorem quadraticRingEnergy_add_constant (q : ℝ) {ℓ : ℕ} (y : RingIncrements ℓ) (m : ℝ) :
    quadraticRingEnergy q (fun i ↦ y.val i+m) =
      quadraticRingEnergy q y.val+(1-q)/3*(ℓ:ℝ)*m^2 := by
  rw [quadraticRingEnergy_eq,quadraticRingEnergy_eq]
  have hSq (i : Fin ℓ) : (y.val i+m)^2 = y.val i^2+(2*m)*y.val i+m^2 := by ring
  have hDiff (i : Fin ℓ) :
      y.val i+m-(y.val ((finRotate ℓ).symm i)+m) =
        y.val i-y.val ((finRotate ℓ).symm i) := by ring
  have hZero : (∑ i, y.val i) = 0 := y.property
  simp only [hSq,hDiff,Finset.sum_add_distrib,← Finset.mul_sum,
    hZero,mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end NHBandPoisson
