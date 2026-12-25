module

public import NHBandPoisson.PoissonDirectionProjective
public import NHBandPoisson.SpectralRotation

/-! Sign averaging for the two linear forms in the directional statistic
and the cofactor weight. No simultaneous diagonalization is required. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


variable {J : Type*} [Fintype J]

def directionSign (s : J → Bool) (i : J) : ℂ := if s i then 1 else -1

def directionReflect (s : J → Bool) (v : J → ℂ) : J → ℂ := fun i ↦ v i * directionSign s i

theorem directionReflect_law (s : J → Bool) :
    MeasurePreserving (directionReflect s) (directionGaussian J) (directionGaussian J) := by
  refine measurePreserving_pi _ _ fun i ↦ ⟨?_,circularGaussian_map_mul_unit _ (directionSign s i) ?_⟩
  · fun_prop
  · unfold directionSign
    split <;> simp

omit [Fintype J] in
theorem directionSign_norm (s : J → Bool) (i : J) : ‖directionSign s i‖=1 := by
  unfold directionSign
  split <;> simp

theorem directionReflect_total (s : J → Bool) (v : J → ℂ) :
    directionTotal (directionReflect s v)=directionTotal v := by
  simp only [directionTotal,directionReflect,norm_mul,directionSign_norm,mul_one]

theorem directionReflect_average (s : J → Bool) (v : J → ℂ) (b : J → ℝ) :
    directionAverage b (directionReflect s v)=directionAverage b v := by
  unfold directionAverage
  rw [directionReflect_total]
  simp only [directionReflect,norm_mul,directionSign_norm,mul_one]

private theorem direction_sign_sq (x y : ℂ) :
    ‖x+y‖^2+‖x-y‖^2 = 2*‖x‖^2+2*‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

private theorem direction_sign_four (x y : ℂ) :
    ‖x+y‖^4+‖x-y‖^4 ≤ 2*‖x‖^4+12*‖x‖^2*‖y‖^2+2*‖y‖^4 := by
  rw [show ‖x+y‖^4=(‖x+y‖^2)^2 by ring,show ‖x-y‖^4=(‖x-y‖^2)^2 by ring,
    norm_add_sq_real,norm_sub_sq_real]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs] at h
  nlinarith only [h]

private def directionFlip [DecidableEq J] (i : J) : (J → Bool) ≃ (J → Bool) :=
  Function.Involutive.toPerm (fun s j ↦ if j=i then !(s j) else s j)
    (by intro s; funext j; by_cases h : j=i <;> simp [h])

private def directionSignSum (S : Finset J) (x : J → ℂ) (s : J → Bool) :=
  ∑ j∈S,x j * directionSign s j

variable [DecidableEq J]

set_option maxHeartbeats 600000 in
private theorem direction_sign_moments (S : Finset J) (x : J → ℂ) :
    let N : ℝ := Fintype.card (J → Bool)
    let a := ∑ j∈S, ‖x j‖^2
    (∑ s,‖directionSignSum S x s‖^2)=N*a ∧
    (∑ s,‖directionSignSum S x s‖^4)≤3*N*a^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [directionSignSum]
  | @insert i S hi ih =>
    let N : ℝ := Fintype.card (J → Bool)
    let a := ∑ j∈S, ‖x j‖^2
    let X := directionSignSum S x
    let Y := directionSignSum (insert i S) x
    have hXY (s : J → Bool) : Y s=X s+x i*directionSign s i := by
      unfold X Y directionSignSum
      rw [Finset.sum_insert hi,add_comm]
    have hFlip (s : J → Bool) : Y (directionFlip i s)=X s-x i*directionSign s i := by
      have he : X (directionFlip i s)=X s := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h : j≠i := fun h ↦ hi (h ▸ hj)
        simp [directionSign,directionFlip,Function.Involutive.toPerm,h]
      have hi' : directionSign (directionFlip i s) i= -directionSign s i := by
        cases h : s i <;> simp [directionSign,directionFlip,Function.Involutive.toPerm,h]
      rw [hXY,he,hi',mul_neg,sub_eq_add_neg]
    have he (k : ℕ) : 2*(∑ s,‖Y s‖^k) =
        ∑ s,(‖X s+x i*directionSign s i‖^k+‖X s-x i*directionSign s i‖^k) := by
      rw [two_mul,Finset.sum_add_distrib]
      exact congrArg₂ (·+·) (Finset.sum_congr rfl fun s _ ↦ by rw [hXY])
        (Fintype.sum_equiv (directionFlip i).symm _ _ fun s ↦ by
          conv_lhs => rw [← (directionFlip i).apply_symm_apply s,hFlip])
    have h2 : (∑ s,‖X s‖^2)=N*a := ih.1
    have h4 : (∑ s,‖X s‖^4)≤3*N*a^2 := ih.2
    dsimp only
    rw [Finset.sum_insert hi]
    constructor
    · have ht := he 2
      simp_rw [direction_sign_sq,norm_mul,directionSign_norm,mul_one,Finset.sum_add_distrib,
        ← Finset.mul_sum,h2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
      change (∑ s,‖Y s‖^2)=N*(‖x i‖^2+a)
      unfold N at *
      linarith only [ht]
    · have ht := (he 4).le.trans (Finset.sum_le_sum fun s _ ↦
        direction_sign_four (X s) (x i*directionSign s i))
      simp_rw [norm_mul,directionSign_norm,mul_one,Finset.sum_add_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,h2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
      change (∑ s,‖Y s‖^4)≤3*N*(‖x i‖^2+a)^2
      have hN : 0≤N := Nat.cast_nonneg _
      unfold N at *
      nlinarith only [ht,h4,mul_nonneg hN (pow_nonneg (norm_nonneg (x i)) 4)]

theorem directionSign_second (x : J → ℂ) :
    (∑ s : J → Bool, ‖∑ i,x i*directionSign s i‖^2) =
      (Fintype.card (J → Bool):ℝ)*∑ i,‖x i‖^2 :=
  (direction_sign_moments Finset.univ x).1

theorem directionSign_pair (x y : J → ℂ) :
    (∑ s : J → Bool, ‖∑ i,x i*directionSign s i‖^2 * ‖∑ i,y i*directionSign s i‖^2) ≤
      3*(Fintype.card (J → Bool):ℝ)*(∑ i,‖x i‖^2)*(∑ i,‖y i‖^2) := by
  let X := directionSignSum Finset.univ x
  let Y := directionSignSum Finset.univ y
  let N : ℝ := Fintype.card (J → Bool)
  let a := ∑ i,‖x i‖^2
  let b := ∑ i,‖y i‖^2
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ ‖X s‖^2) (fun s ↦ ‖Y s‖^2)
  simp only [← pow_mul,show (2:ℕ)*2=4 by decide] at h
  have hX : (∑ s,‖X s‖^4)≤3*N*a^2 := (direction_sign_moments Finset.univ x).2
  have hY : (∑ s,‖Y s‖^4)≤3*N*b^2 := (direction_sign_moments Finset.univ y).2
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.trans (mul_le_mul hX hY (by positivity) (by unfold N; positivity))).trans_eq ?_
  change 3*N*a^2*(3*N*b^2)=(3*N*a*b)^2
  ring

end NHBandPoisson

