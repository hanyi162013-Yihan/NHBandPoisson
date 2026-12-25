module

public import NHBandPoisson.GinibreFlatCompactAsymptotic

/-! The exact zero-source compact partition, computed at precision
W minus k, is relatively close to the flat Gaussian volume at W. -/

@[expose] public noncomputable section

namespace NHBandPoisson

set_option maxHeartbeats 2800000 in
theorem exists_ginibreFlatCompactPrecisionComparison (k : ℕ) :
    ∃ T C : ℝ, 0<T ∧ 0<C ∧ ∀ W l : ℕ, 2*k<W →
      (l+1:ℝ)/(W:ℝ)≤T →
      ∃ Z : ℝ, 0<Z ∧ ginibreFlatCompactNormalization (l+1) k (W-k)=(Z:ℂ) ∧
        |ginibreFlatCompactGaussianPrefactor W (l+1) k/Z-1|≤C*((l+1:ℝ)/(W:ℝ)) := by
  let p := (k:ℝ)^2/2
  let B := (k:ℝ)*((k:ℝ)^2+1)
  let A := 2*p*(k:ℝ)+2*B+1
  have hp : 0≤p := by unfold p; positivity
  have hB : 0≤B := by unfold B; positivity
  have hA : 0<A := by unfold A; positivity
  refine ⟨A⁻¹,2*A,inv_pos.mpr hA,by positivity,?_⟩
  intro W l hW hSmall
  let n := W-k
  let L := l+1
  let G₀ := ginibreFlatCompactGaussianPrefactor n L k
  let G₁ := ginibreFlatCompactGaussianPrefactor W L k
  have hn : 0<n := by unfold n; omega
  have hW₀ : 0<W := by omega
  have hn₀ : (0:ℝ)<n := by exact_mod_cast hn
  have hW' : (0:ℝ)<W := by exact_mod_cast hW₀
  have hL : 0<L := by unfold L; omega
  have hG₀ : 0<G₀ := by unfold G₀ ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant; positivity
  have hG₁ : 0<G₁ := by unfold G₁ ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant; positivity
  have hnW : (n:ℝ)≤W := by exact_mod_cast (Nat.sub_le W k)
  have hWn : (W:ℝ)≤2*(n:ℝ) := by
    exact_mod_cast (show W≤2*n by unfold n; omega)
  have hnInv : 1/(n:ℝ)≤2/(W:ℝ) := by
    rw [div_le_div_iff₀ hn₀ hW',one_mul]
    exact hWn
  have hLog₀ : 0≤Real.log ((W:ℝ)/(n:ℝ)) :=
    Real.log_nonneg ((le_div_iff₀ hn₀).mpr (by simpa only [one_mul] using hnW))
  have hLog₁ : Real.log ((W:ℝ)/(n:ℝ))≤(k:ℝ)/(n:ℝ) := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hW' hn₀)
    refine ht.trans_eq ?_
    have he : (n:ℝ)=(W:ℝ)-(k:ℝ) := Nat.cast_sub (by omega)
    field_simp
    linarith
  have hLogs : Real.log G₁-Real.log G₀ = -p*(l:ℝ)*Real.log ((W:ℝ)/(n:ℝ)) := by
    unfold G₁ G₀
    rw [log_ginibreFlatCompactGaussianPrefactor hW₀ hL,log_ginibreFlatCompactGaussianPrefactor hn hL,
      Real.log_div hW'.ne' hn₀.ne']
    unfold L p
    push_cast
    ring
  obtain ⟨e,he,hZ⟩ := exists_ginibreFlatCompactNormalization_error n l k hn
  let Z := G₀*Real.exp e
  have hZ' : 0<Z := mul_pos hG₀ (Real.exp_pos _)
  refine ⟨Z,hZ',hZ,?_⟩
  have hlog : Real.log (G₁/Z)=-p*(l:ℝ)*Real.log ((W:ℝ)/(n:ℝ))-e := by
    rw [Real.log_div hG₁.ne' hZ'.ne',show Z=G₀*Real.exp e from rfl,
      Real.log_mul hG₀.ne' (Real.exp_ne_zero _),Real.log_exp,← sub_sub,hLogs]
  have hL₀ : (0:ℝ)≤l+1 := by positivity
  have hL₁ : (l:ℝ)≤l+1 := le_add_of_nonneg_right zero_le_one
  have hErr : |Real.log (G₁/Z)|≤A*((l+1:ℝ)/(W:ℝ)) := by
    rw [hlog]
    have hh : |(-p*(l:ℝ))*Real.log ((W:ℝ)/(n:ℝ))|≤
        p*(l+1:ℝ)*((k:ℝ)/(n:ℝ)) := by
      rw [abs_mul,neg_mul,abs_neg,abs_of_nonneg hLog₀,abs_of_nonneg (by positivity)]
      gcongr
    have h' : |e|≤B*(l+1:ℝ)/(n:ℝ) := by
      simpa only [B,Nat.cast_add,Nat.cast_one] using he
    calc
      _ ≤ p*(l+1:ℝ)*((k:ℝ)/(n:ℝ))+B*(l+1:ℝ)/(n:ℝ) := (abs_sub _ _).trans (add_le_add hh h')
      _ = (p*(k:ℝ)+B)*(l+1:ℝ)*(1/(n:ℝ)) := by ring
      _ ≤ (p*(k:ℝ)+B)*(l+1:ℝ)*(2/(W:ℝ)) := mul_le_mul_of_nonneg_left hnInv (by positivity)
      _ = (2*p*(k:ℝ)+2*B)*((l+1:ℝ)/(W:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold A; linarith) (by positivity)
  have hOne : A*((l+1:ℝ)/(W:ℝ))≤1 := by
    have h := mul_le_mul_of_nonneg_left hSmall hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at h
  have hAbs := Real.abs_exp_sub_one_le (hErr.trans hOne)
  rw [Real.exp_log (div_pos hG₁ hZ')] at hAbs
  exact hAbs.trans ((mul_le_mul_of_nonneg_left hErr zero_le_two).trans_eq (by ring))

end NHBandPoisson
