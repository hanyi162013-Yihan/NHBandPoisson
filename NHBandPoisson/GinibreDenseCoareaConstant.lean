module

public import NHBandPoisson.GinibreDenseCalibration
public import NHBandPoisson.SchurFlagVolumeFactor
public import NHBandPoisson.SchurFlagJacobian

/-! The absolute dense normalization in Lemma 12.3. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def ginibreTriangularDimension (k : ℕ) : ℕ := ∑ j : Fin k, j.val

theorem card_ginibreFlagLowerEntry (k : ℕ) :
    Fintype.card (FlagLowerEntry k)=ginibreTriangularDimension k := by
  let e : FlagLowerEntry k ≃ (Σ j : Fin k, Fin j.val) :=
    { toFun := fun x ↦ ⟨x.2.val,⟨x.1.val,x.2.property⟩⟩
      invFun := fun x ↦ ⟨⟨x.2.val,x.2.isLt.trans x.1.isLt⟩,⟨x.1,x.2.isLt⟩⟩
      left_inv := by rintro ⟨j,i,h⟩; rfl
      right_inv := by rintro ⟨j,i⟩; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [ginibreTriangularDimension]

theorem two_mul_ginibreTriangularDimension_add (k : ℕ) :
    2*ginibreTriangularDimension k+k=k*k := by
  induction k with
  | zero => simp [ginibreTriangularDimension]
  | succ k hk =>
    unfold ginibreTriangularDimension at *
    rw [Fin.sum_univ_castSucc,show (Fin.last k).val=k by rfl]
    simp only [Fin.val_castSucc]
    nlinarith

private theorem ginibreFlatFactorialMoment_split (m k : ℕ) :
    ginibreFlatFactorialMoment m k =
      (∏ j : Fin k, ((m+j.val).factorial:ℝ)) / ∏ j : Fin k, (j.val.factorial:ℝ) := by
  unfold ginibreFlatFactorialMoment
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((m+j).factorial:ℝ)/(j.factorial:ℝ)),
    Finset.prod_div_distrib]

theorem schurFlagReferenceVolumeFactor_dense (k m : ℕ) :
    schurFlagReferenceVolumeFactor (k+m) k =
      Real.pi^(k*m+ginibreTriangularDimension k)/
        ∏ j : Fin k, ((m+j.val).factorial:ℝ) := by
  have hRev (j : Fin k) : k+m-((Fin.revPerm j).val+1)=m+j.val := by
    simp only [Fin.revPerm_apply,Fin.val_rev]
    have hj := j.isLt
    omega
  unfold schurFlagReferenceVolumeFactor
  rw [← Equiv.prod_comp (Fin.revPerm : Fin k ≃ Fin k)
    (fun j : Fin k ↦ Real.pi^(k+m-(j.val+1))/((k+m-(j.val+1)).factorial:ℝ))]
  simp_rw [hRev]
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem ginibreDenseCoareaConstant (k m : ℕ) (hN : 0<k+m) :
    let N := k+m
    let b := ginibreTriangularDimension k
    schurFlagReferenceVolumeFactor N k*((N:ℝ)/Real.pi)^(k*N)*
      ginibreDenseMoment m k N*(Real.pi/(N:ℝ))^b =
      (N:ℝ)^(k+b)/(Real.pi^k*(∏ j : Fin k, (j.val.factorial:ℝ))) := by
  let N := k+m
  let b := ginibreTriangularDimension k
  have hN₀ : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  have hπ : Real.pi≠0 := Real.pi_pos.ne'
  have hF : (∏ j : Fin k, ((m+j.val).factorial:ℝ))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ by positivity)
  have hJ : (∏ j : Fin k, (j.val.factorial:ℝ))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ by positivity)
  have hb : 2*b+k=k*k := two_mul_ginibreTriangularDimension_add k
  have hExp : k*N=(k*m+b)+b+k := by unfold N; rw [Nat.mul_add]; omega
  change schurFlagReferenceVolumeFactor N k*((N:ℝ)/Real.pi)^(k*N)*
    ginibreDenseMoment m k N*(Real.pi/(N:ℝ))^b=_
  rw [show schurFlagReferenceVolumeFactor N k=_ from schurFlagReferenceVolumeFactor_dense k m,
    ginibreDenseMoment,ginibreFlatFactorialMoment_split,hExp,div_pow,div_pow,inv_pow]
  simp only [pow_add]
  field_simp
  ring

end NHBandPoisson
