module

public import NHBandPoisson.OpenKernelReferenceBranch

/-! Uniform upper and lower envelopes for each local table factor. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

theorem sum_maskedLocalShare_eq_one (J : Finset (Fin 3)) (hJ : J.Nonempty) (u v : ℝ) :
    (∑ j, maskedLocalShare J u v j)=1 := by
  unfold maskedLocalShare
  rw [← Finset.sum_div,div_self (maskedShareDenominator_pos J hJ u v).ne']

theorem abs_openPathIncidentLog_le {n : ℕ} (endVertex : Fin n → Fin (n+1))
    (hi : Function.Injective endVertex) (y : Fin n → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hy : ∀ i, |y i|≤D) (b : Fin (n+1)) : |openPathIncidentLog endVertex y b|≤D := by
  unfold openPathIncidentLog
  by_cases h : ∃ i, endVertex i=b
  · obtain ⟨i,hi'⟩ := h
    rw [← hi']
    simpa only [hi.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hy i
  · have hz : ∑ i : Fin n, (if endVertex i=b then y i else 0)=0 := by
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun hi ↦ h ⟨i,hi⟩)
    rw [hz,abs_zero]
    exact hD

theorem shareRootRatio_envelope (u v D : ℝ) (hD : 0 ≤ D) (hu : |u|≤D) (hv : |v|≤D)
    (j : Fin 3) : Real.exp (-D/2) ≤ shareRootRatio u v j ∧ shareRootRatio u v j ≤ Real.exp (D/2) := by
  have hlu := (abs_le.mp hu).1
  have hru := (abs_le.mp hu).2
  have hlv := (abs_le.mp hv).1
  have hrv := (abs_le.mp hv).2
  unfold shareRootRatio
  split_ifs
  · constructor <;> apply Real.exp_le_exp.mpr <;> linarith
  · constructor
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
  · constructor <;> apply Real.exp_le_exp.mpr <;> linarith

theorem maskedReferenceLocalMinor_envelope (J E : Finset (Fin 3)) (hJ : 1 ∈ J) (hE : 1 ∉ E)
    (D u v β q : ℝ) (hD : 0 ≤ D) (hu : |u|≤D) (hv : |v|≤D)
    (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Real.exp (-3*D)/3 ≤ maskedReferenceLocalMinor J u v β q E ∧
      maskedReferenceLocalMinor J u v β q E ≤ Real.exp (2*D)*(1+β) := by
  let p := maskedLocalShare J u v
  let S := ∑ j, maskedShareNumerator J u v j
  let R := ∏ j ∈ E, shareRootRatio u v j
  have hS : 0 < S := maskedShareDenominator_pos J ⟨1,hJ⟩ _ _
  have hp (j : Fin 3) : 0 ≤ p j := maskedLocalShare_nonneg J u v j
  have hSum : (∑ j, p j)=1 := sum_maskedLocalShare_eq_one J ⟨1,hJ⟩ u v
  have hSumLe (K : Finset (Fin 3)) : (∑ j ∈ K, p j) ≤ 1 := by
    rw [← hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) (fun j _ _ ↦ hp j)
  have hpCenter : p 1 ≤ 1 := by simpa using hSumLe {1}
  have hSbound : S ≤ 3*Real.exp D := by
    unfold S
    calc
      _ ≤ ∑ _j : Fin 3, Real.exp D := by
        apply Finset.sum_le_sum
        intro j _
        unfold maskedShareNumerator shareNumerator
        split_ifs
        · exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hu).1])
        · exact Real.one_le_exp hD
        · exact Real.exp_le_exp.mpr (abs_le.mp hv).2
        · exact (Real.exp_pos _).le
      _ = _ := by simp [nsmul_eq_mul]
  have hPmin : 1/(3*Real.exp D) ≤ p 1 := by
    have hp1 : p 1=1/S := by simp [p,S,maskedLocalShare,maskedShareNumerator,hJ,shareNumerator]
    rw [hp1]
    exact one_div_le_one_div_of_le hS hSbound
  have hCard : (E.card : ℝ)≤3 := by
    exact_mod_cast ((Finset.card_le_univ E).trans_eq (Fintype.card_fin 3))
  have hRmin : Real.exp (-2*D) ≤ R := by
    calc
      _ ≤ (Real.exp (-D/2))^E.card := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith only [hD,mul_nonneg (sub_nonneg.mpr hCard) hD])
      _ ≤ _ := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
          (fun j _ ↦ (shareRootRatio_envelope u v D hD hu hv j).1)
  have hRmax : R ≤ Real.exp (2*D) := by
    calc
      _ ≤ (Real.exp (D/2))^E.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (shareRootRatio_pos _ _ _).le)
          (fun j _ ↦ (shareRootRatio_envelope u v D hD hu hv j).2)
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith only [hD,mul_nonneg (sub_nonneg.mpr hCard) hD])
  let U := ∑ j ∈ Eᶜ, p j
  let V := ∑ j ∈ E, p j
  have hV : 0 ≤ V := Finset.sum_nonneg fun j _ ↦ hp j
  have hQ : 0 ≤ β*q*p 1*V := mul_nonneg (mul_nonneg (mul_nonneg hβ hq) (hp 1)) hV
  have hUmin : 1/(3*Real.exp D) ≤ U := hPmin.trans
    (Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_compl.mpr hE))
  have hQmax : β*q*p 1*V ≤ β := by
    have h1 : β*q≤β := mul_le_of_le_one_right hβ hq'
    have h2 : β*q*p 1≤β*q := mul_le_of_le_one_right (mul_nonneg hβ hq) hpCenter
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hβ hq) (hp 1)) (hSumLe E)).trans (h2.trans h1)
  change _ ≤ R*(U+β*q*p 1*V) ∧ R*(U+β*q*p 1*V) ≤ _
  constructor
  · have hpos : 0 ≤ 1/(3*Real.exp D) := by positivity
    calc
      _ = Real.exp (-2*D)*(1/(3*Real.exp D)) := by
        rw [show -3*D = -2*D-D by ring,Real.exp_sub]
        ring
      _ ≤ _ := mul_le_mul hRmin (hUmin.trans (le_add_of_nonneg_right hQ)) hpos
        ((Real.exp_pos (-2*D)).le.trans hRmin)
  · exact mul_le_mul hRmax (add_le_add (hSumLe Eᶜ) hQmax)
      (add_nonneg (Finset.sum_nonneg fun j _ ↦ hp j) hQ) (Real.exp_pos _).le

end NHBandPoisson
