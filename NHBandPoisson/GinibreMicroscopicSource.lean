module

public import NHBandPoisson.GinibreRingRadialTraceOffset
public import NHBandPoisson.GinibreAngularFractionalClosure

/-! Exact source expansion and cancellation of its cyclic linear increment term. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

def ginibreConjugatedSource (D : M) (u : U) : M :=
  u.valᴴ*D*u.val

def ginibreMicroscopicLinearSource (a : ℂ) (D : M) (u : U) : M :=
  (star a) • ginibreConjugatedSource D u+a • Dᴴ

theorem trace_ginibreConjugatedSource (D : M) (u : U) :
    (ginibreConjugatedSource D u).trace=D.trace := by
  unfold ginibreConjugatedSource
  have h : u.val*u.valᴴ=1 := Unitary.mul_star_self_of_mem u.property
  rw [Matrix.trace_mul_cycle,h,Matrix.one_mul]

theorem ginibreConjugatedSource_adjoint (D : M) (u : U) :
    (ginibreConjugatedSource D u)ᴴ=ginibreConjugatedSource Dᴴ u := by
  simp only [ginibreConjugatedSource,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  exact (Matrix.mul_assoc _ _ _).symm

theorem trace_ginibreMicroscopicLinearSource (a : ℂ) (D : M) (u : U) :
    (ginibreMicroscopicLinearSource a D u).trace=star a*D.trace+a*star D.trace := by
  simp only [ginibreMicroscopicLinearSource,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_conjTranspose,trace_ginibreConjugatedSource,smul_eq_mul]

private theorem trace_ginibreMicroscopicSource_expanded (a : ℂ) (ε : ℝ) (B D R : M) :
    (((a • (1:M))+(ε:ℂ) • D)*B*((star a) • (1:M)+(ε:ℂ) • R)).trace =
      (‖a‖^2:ℝ) • B.trace+(ε:ℂ)*(((star a) • D+a • R)*B).trace+
        ((ε:ℂ)^2)*(D*B*R).trace := by
  have hA : a*star a=(‖a‖^2:ℝ) := by rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm B R,Complex.real_smul]
  linear_combination B.trace*hA

theorem trace_ginibreRingRadialShift_microscopic
    {l : ℕ} (a : ℂ) (ε : ℝ) (w : F → ℂ) (Y : Fin (l+1) → U) (i : Fin (l+1))
    (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det) :
    let G := (ginibreRingRadialAngularFactor Y i)⁻¹
    let D := Matrix.diagonal w
    let Z := ginibreConjugatedSource D (Y i)
    let B := ginibreMicroscopicLinearSource a D (Y i)
    (ginibreRingRadialShift (fun j ↦ a+(ε:ℂ)*w j) Y i).trace =
      (‖a‖^2:ℝ) • G.trace+(ε:ℂ)*(B*G).trace+((ε:ℂ)^2)*(Z*G*Dᴴ).trace := by
  intro G D Z B
  let T := (Y i).val
  let A := Matrix.diagonal (fun j ↦ a+(ε:ℂ)*w j)
  have hT : Tᴴ*T=1 := complexUnitary_conjTranspose_mul (Y i)
  have hA : A=a • (1:M)+(ε:ℂ) • D := by
    ext j h
    by_cases hj : j=h <;> simp [A,D,hj]
  have hConj : Tᴴ*A*T=a • (1:M)+(ε:ℂ) • Z := by
    rw [hA,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,hT]
    rfl
  have hAdj : Aᴴ=(star a) • (1:M)+(ε:ℂ) • Dᴴ := by
    rw [hA]
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Complex.star_def,Complex.conj_ofReal]
  rw [ginibreRingRadialShift_eq_angularInverse _ _ _ hΓ]
  change (A*(T*G)*Aᴴ*Tᴴ).trace = _
  rw [Matrix.trace_mul_comm _ Tᴴ]
  have hGroup : Tᴴ*(A*(T*G)*Aᴴ)=(Tᴴ*A*T)*G*Aᴴ := by noncomm_ring
  rw [hGroup,hConj,hAdj]
  exact trace_ginibreMicroscopicSource_expanded a ε G Z Dᴴ

theorem trace_ginibreConjugatedSource_increment (D ξ : M) (hξ : ξ.IsHermitian) (u : U) :
    (ginibreConjugatedSource D (u*ginibreHermitianExponential ξ hξ)*ξ).trace =
      (ginibreConjugatedSource D u*ξ).trace := by
  let t := ginibreHermitianExponential ξ hξ
  let T := t.val
  let A := ginibreConjugatedSource D u
  have hC : Commute T ξ := ((Commute.refl ξ).smul_left Complex.I).exp_left
  have hT : T*Tᴴ=1 := Unitary.mul_star_self_of_mem t.property
  have hForm : ginibreConjugatedSource D (u*t)=Tᴴ*A*T := by
    change ((u.val*T)ᴴ*D)*(u.val*T)=Tᴴ*(u.valᴴ*D*u.val)*T
    rw [Matrix.conjTranspose_mul]
    noncomm_ring
  change (ginibreConjugatedSource D (u*t)*ξ).trace=(A*ξ).trace
  rw [hForm]
  calc
    _ = (Tᴴ*A*(T*ξ)).trace := by rw [Matrix.mul_assoc (Tᴴ*A) T ξ]
    _ = ((T*ξ)*Tᴴ*A).trace := Matrix.trace_mul_cycle _ _ _
    _ = (ξ*A).trace := by rw [hC.eq,Matrix.mul_assoc ξ T Tᴴ,hT,Matrix.mul_one]
    _ = _ := Matrix.trace_mul_comm _ _

theorem trace_ginibreMicroscopicLinearSource_increment
    (a : ℂ) (D ξ : M) (hξ : ξ.IsHermitian) (u : U) :
    (ginibreMicroscopicLinearSource a D (u*ginibreHermitianExponential ξ hξ)*ξ).trace =
      (ginibreMicroscopicLinearSource a D u*ξ).trace := by
  simp only [ginibreMicroscopicLinearSource,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,trace_ginibreConjugatedSource_increment]

theorem sum_trace_ginibreMicroscopicLinearSource_diff_eq_zero
    {J : Type*} [Fintype J] (prev : J ≃ J) (a : ℂ) (D : M)
    (Y : J → U) (ξ : J → M) (hξ : ∀ i, (ξ i).IsHermitian)
    (hY : ∀ i, Y (prev.symm i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) :
    (∑ i, (ginibreMicroscopicLinearSource a D (Y i)*(ξ (prev i)-ξ i)).trace)=0 := by
  let B (i : J) := ginibreMicroscopicLinearSource a D (Y i)
  change (∑ i, (B i*(ξ (prev i)-ξ i)).trace)=0
  have hShift : (∑ i, (B i*ξ (prev i)).trace)=∑ i, (B (prev.symm i)*ξ i).trace := by
    have h := prev.symm.sum_comp (fun i ↦ (B i*ξ (prev i)).trace)
    simpa only [Equiv.apply_symm_apply] using h.symm
  simp only [Matrix.mul_sub,Matrix.trace_sub,Finset.sum_sub_distrib]
  rw [hShift]
  have hLin (i : J) : (B (prev.symm i)*ξ i).trace=(B i*ξ i).trace := by
    unfold B
    rw [hY]
    exact trace_ginibreMicroscopicLinearSource_increment a D (ξ i) (hξ i) (Y i)
  simp only [hLin,sub_self]

end NHBandPoisson
