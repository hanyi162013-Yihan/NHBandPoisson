module

public import NHBandPoisson.CrossoverRingPhysicalBorder
public import NHBandPoisson.CrossoverRankOneLocalDeterminant
public import NHBandPoisson.CrossoverRankOneProfileInverseBound
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The rank-one physical frames obtained from the positive log
increments and compact angular increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => (Fin 1 × Fin 1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

def crossoverRankOneCircleUnitary (z : Circle) : ComplexUnitary (Fin 1) :=
  ⟨crossoverRankOneScalarMatrix (z:ℂ),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (crossoverRankOneScalarMatrix (z:ℂ))ᴴ*crossoverRankOneScalarMatrix (z:ℂ)=1
    simp only [crossoverRankOneScalarMatrix,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Matrix.mul_smul,Matrix.mul_one,smul_smul]
    rw [show (z:ℂ)*(star (z:ℂ))=1 by
      change (z:ℂ)*conj (z:ℂ)=1
      rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]]
    exact one_smul _ _⟩

def crossoverRankOneAngularFrame (y : J → ℝ) (i : J) : ComplexUnitary (Fin 1) :=
  crossoverRankOneCircleUnitary (Additive.toMul (cyclicPrefixValues (Circle.expHom ∘ y) i))

theorem ginibreRingRelativeUnitary_crossoverRankOneAngularFrame (y : J → ℝ) (m : ℤ)
    (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) (i : J) :
    ginibreRingRelativeUnitary (crossoverRankOneAngularFrame y) i (finRotate (l+1) i) =
      crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y i:ℂ))) := by
  let z := Circle.expHom ∘ y
  have hz : (∑ j, z j)=0 := by
    change (∑ j, Circle.expHom (y j))=0
    rw [← map_sum,hy]
    exact Circle.exp_two_pi_mul_int m
  have hu := cyclicPrefixValues_difference z hz i
  let v := fun j ↦ Additive.toMul (cyclicPrefixValues z j)
  have he : v i/(v (finRotate (l+1) i)) = Circle.exp (-y i) := by
    rw [Circle.exp_neg]
    have h := congrArg (fun t : Additive Circle ↦ (Additive.toMul t)⁻¹) hu
    change (v (finRotate (l+1) i) / v i)⁻¹ = (Circle.exp (y i))⁻¹ at h
    rwa [inv_div] at h
  unfold ginibreRingRelativeUnitary crossoverRankOneAngularFrame
  change crossoverRankOneScalarMatrix (v i:ℂ)*(crossoverRankOneScalarMatrix (v (finRotate (l+1) i):ℂ))ᴴ=_
  simp only [crossoverRankOneScalarMatrix,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]
  congr 1
  rw [show star (v (finRotate (l+1) i):ℂ) = (v (finRotate (l+1) i):ℂ)⁻¹ from
    (Circle.coe_inv_eq_conj _).symm,mul_comm,← div_eq_mul_inv,← Circle.coe_div,he,Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem crossoverRankOneLocalGauged_eq_ring (b y : J → ℝ) (m : ℤ)
    (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) (R : J → ℂ) (a : ℂ) :
    crossoverRankOneLocalGauged b y R a = ginibreRingGaugedAugmented
      (fun i ↦ crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ))
      (fun i ↦ crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ))
      (fun i ↦ crossoverRankOneScalarMatrix (R i)) (crossoverRankOneAngularFrame y) a := by
  rw [← crossoverLocalGaugedAugmented_eq]
  unfold crossoverRankOneLocalGauged
  congr 1
  funext i
  exact (ginibreRingRelativeUnitary_crossoverRankOneAngularFrame y m hy i).symm

def crossoverRankOnePhysicalMass (b : J → ℝ) (i : J) : ℝ :=
  Real.exp (cyclicPrefixValues b i)/((∑ j, Real.exp (cyclicPrefixValues b j))/((l+1:ℕ):ℝ))

theorem crossoverRankOnePhysicalMass_pos (b : J → ℝ) (i : J) :
    0 < crossoverRankOnePhysicalMass b i := by
  have h := Finset.sum_pos (s := Finset.univ) (f := fun j ↦ Real.exp (cyclicPrefixValues b j))
    (fun j _ ↦ Real.exp_pos _) ⟨i,Finset.mem_univ _⟩
  unfold crossoverRankOnePhysicalMass
  positivity

theorem sum_crossoverRankOnePhysicalMass (b : J → ℝ) :
    (∑ i, crossoverRankOnePhysicalMass b i)=((l+1:ℕ):ℝ) := by
  unfold crossoverRankOnePhysicalMass
  rw [← Finset.sum_div]
  have h : 0 < ∑ j, Real.exp (cyclicPrefixValues b j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0,Finset.mem_univ _⟩
  field_simp [h.ne']

def crossoverRankOnePhysicalFrame (b : J → ℝ) (i : J) : Matrix X X ℂ :=
  (Real.sqrt (crossoverRankOnePhysicalMass b i):ℂ) • (1 : Matrix X X ℂ)

theorem crossoverRankOnePhysicalFrame_gram (b : J → ℝ) (i : J) :
    crossoverRankOnePhysicalFrame b i*(crossoverRankOnePhysicalFrame b i)ᴴ =
      (crossoverRankOnePhysicalMass b i:ℂ) • (1 : Matrix X X ℂ) := by
  simp only [crossoverRankOnePhysicalFrame,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.mul_one,smul_smul,← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (crossoverRankOnePhysicalMass_pos b i).le]

theorem crossoverRankOnePhysicalFrame_unit (b : J → ℝ) (i : J) :
    IsUnit (crossoverRankOnePhysicalFrame b i).det := by
  unfold crossoverRankOnePhysicalFrame
  rw [Matrix.det_smul,Matrix.det_one,mul_one]
  have hs := Real.sqrt_pos.mpr (crossoverRankOnePhysicalMass_pos b i)
  exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs.ne')).pow _

theorem sum_crossoverRankOnePhysicalFrame_gram (b : J → ℝ) :
    (∑ i, crossoverRankOnePhysicalFrame b i*(crossoverRankOnePhysicalFrame b i)ᴴ) =
      ((l+1:ℕ):ℝ) • (1 : Matrix X X ℂ) := by
  simp only [crossoverRankOnePhysicalFrame_gram,← Finset.sum_smul,← Complex.ofReal_sum,
    sum_crossoverRankOnePhysicalMass]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul]

theorem crossoverRankOnePhysicalMass_ratio (b : J → ℝ) (hb : (∑ i, b i)=0) (i : J) :
    crossoverRankOnePhysicalMass b (finRotate (l+1) i)/crossoverRankOnePhysicalMass b i =
      Real.exp (b i) := by
  unfold crossoverRankOnePhysicalMass
  have h : 0 < ∑ j, Real.exp (cyclicPrefixValues b j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i,Finset.mem_univ _⟩
  rw [div_div_div_cancel_right₀ (by positivity),← Real.exp_sub,cyclicPrefixValues_difference b hb i]

theorem cyclicPrefixValues_eq_sum_prefixBonds_addCommGroup
    {A : Type*} [AddCommGroup A] (b : J → A) (i : J) :
    cyclicPrefixValues b i = ∑ j ∈ prefixBonds i, b j := by
  unfold cyclicPrefixValues
  symm
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro j _ k _ h
    exact Fin.ext h
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact ⟨⟨j,h.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩
  · intro j _
    rw [dite_eq_left j.isLt]

theorem cyclicPrefixValues_eq_sum_prefixBonds (b : J → ℝ) (i : J) :
    cyclicPrefixValues b i = ∑ j ∈ prefixBonds i, b j :=
  cyclicPrefixValues_eq_sum_prefixBonds_addCommGroup b i

theorem crossoverRankOnePhysicalMass_eq_profile (b : RingIncrements (l+1)) (i : J) :
    crossoverRankOnePhysicalMass b.val i =
      ringScaledBlockMassPath (l+1) 1 (ringIncrementPathReadout (l+1) 1 b) (quadraticRingSiteTime i) := by
  simp only [crossoverRankOnePhysicalMass,cyclicPrefixValues_eq_sum_prefixBonds,ringScaledBlockMassPath,
    ContinuousMap.smul_apply,smul_eq_mul,exponentialPath_apply,ringIncrementPathReadout_at_site,one_mul,
    ringPathSiteMean_apply,div_eq_mul_inv,mul_one,mul_comm]

theorem det_ginibreCycleInverseMassMean_crossoverRankOnePhysicalFrame (b : J → ℝ) :
    (ginibreCycleInverseMassMean l (crossoverRankOnePhysicalFrame b)).det =
      (((∑ i, (crossoverRankOnePhysicalMass b i)⁻¹)/((l+1:ℕ):ℝ):ℝ):ℂ) := by
  have hInv (i : J) :
      ((crossoverRankOnePhysicalMass b i:ℂ) • (1 : Matrix X X ℂ))⁻¹ =
        ((crossoverRankOnePhysicalMass b i:ℂ)⁻¹) • (1 : Matrix X X ℂ) := by
    let z := (crossoverRankOnePhysicalMass b i:ℂ)
    have hz := Complex.ofReal_ne_zero.mpr (crossoverRankOnePhysicalMass_pos b i).ne'
    let : Invertible z := invertibleOfNonzero hz
    change (z • (1:Matrix X X ℂ))⁻¹ = z⁻¹ • (1:Matrix X X ℂ)
    rw [Matrix.inv_smul (1 : Matrix X X ℂ) z (by simp),invOf_eq_inv,inv_one]
  simp only [ginibreCycleInverseMassMean,crossoverRankOnePhysicalFrame_gram,hInv,← Finset.sum_smul,
    ← Complex.ofReal_inv,← Complex.ofReal_sum]
  have hSM (x y : ℝ) : x • ((y:ℂ) • (1 : Matrix X X ℂ)) = ((x*y:ℝ):ℂ) • (1 : Matrix X X ℂ) := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  rw [hSM,Matrix.det_smul,Matrix.det_one,Fintype.card_prod,Fintype.card_fin,mul_one,pow_one]
  rw [div_eq_mul_inv,mul_comm]

theorem crossoverRankOnePhysicalReciprocalMean_le (b : J → ℝ) (hb : (∑ i, b i)=0) :
    (∑ i, (crossoverRankOnePhysicalMass b i)⁻¹)/((l+1:ℕ):ℝ) ≤ Real.exp (∑ i, |b i|) := by
  let z : RingIncrements (l+1) := ⟨b,hb⟩
  simp_rw [show b = z.val from rfl,crossoverRankOnePhysicalMass_eq_profile]
  exact crossoverRankOneProfile_inverse_mean_le (Nat.succ_pos _) z

end NHBandPoisson
