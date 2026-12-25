module

public import NHBandPoisson.GinibreCycleNormalStability
public import NHBandPoisson.GinibreJacobiNormalizedStability
public import NHBandPoisson.GinibreL2InversePerturbation

/-! The normalized cycle Jacobi factor is uniformly close to its flat
value when the ambient operator and the normalized frame height are close. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "A" n => ((J×Fin n)⊕J)
local notation "M" => Matrix J J ℂ

theorem norm_ginibreCycleFlatPairedNormals_eq_one (l : ℕ) :
    ‖ginibreCycleFlatPairedNormals l J‖=1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (ginibreCycleFlatPairedNormals l J)
  rw [ginibreCycleFlatPairedNormals_gram,norm_one,← pow_two] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h.symm)

theorem norm_ginibreCycleRawPairedNormals_sub_flat_of_small_height (l : ℕ) (H : Fin (l+1) → M)
    {ε : ℝ} (hε : 0≤ε) (hH : ∀ i, ‖H i-1‖≤ε) (hSmall : (Fintype.card J:ℝ)*ε≤1/2) :
    ‖ginibreCycleRawPairedNormals l H-ginibreCycleFlatPairedNormals l J‖≤
      5*(Fintype.card J:ℝ)*ε := by
  let S := ginibreCycleFrameAdjoint l H
  have hS : ‖S-1‖≤(Fintype.card J:ℝ)*ε := norm_ginibreCycleFrameAdjoint_sub_one_le l H hε hH
  have hsI : (1:Matrix (A l) (A l) ℂ)⁻¹=1 := inv_one
  have hB := isUnit_det_ginibrePerturbed_and_inverse_le (1:Matrix (A l) (A l) ℂ) S (by simp)
    (show (1/2:ℝ)<1 by norm_num) (by
      simpa only [hsI,norm_one,one_mul] using hS.trans hSmall)
  have hInv : ‖S⁻¹‖≤2 := by
    simpa only [hsI,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using hB.2
  have hI : ‖(1:Matrix (A l) (A l) ℂ)⁻¹‖≤2 := by rw [hsI,norm_one]; norm_num
  have hDiff := norm_ginibreMatrixInverse_sub_inverse_le S 1 hB.1 (by simp)
    (show 0≤(2:ℝ) by norm_num) hInv hI
  rw [hsI,show (2:ℝ)^2=4 by norm_num] at hDiff
  refine (norm_ginibreCycleRawPairedNormals_sub_flat_le l H).trans ?_
  calc
    _ ≤ (Fintype.card J:ℝ)*ε+4*((Fintype.card J:ℝ)*ε) :=
      add_le_add hS (hDiff.trans (mul_le_mul_of_nonneg_left hS (by norm_num)))
    _ = _ := by ring

set_option maxHeartbeats 3100000 in
theorem exists_norm_det_ginibreCycleJacobi_heightTube_le {K η : ℝ} (hK : 1≤K) (hη : 0<η) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧
      ∀ l : ℕ, ∀ H : Fin (l+1) → M, ∀ t : ℝ, 0≤t → t≤ε → (∀ i, ‖H i-1‖≤t) →
      ∀ T T₀ : Matrix ((A l)⊕(A l)) ((A l)⊕(A l)) ℂ, IsUnit T.det → IsUnit T₀.det →
      ‖T⁻¹‖≤K → ‖T₀⁻¹‖≤K →
      let V := ginibreCycleRawPairedNormals l H
      let V₀ := ginibreCycleFlatPairedNormals l J
      η≤‖(V₀ᴴ*T₀⁻¹*V₀).det‖ →
      ∀ R : Matrix (J⊕J) (J⊕J) ℂ, (V*R)ᴴ*(V*R)=1 →
      ‖((V*R)ᴴ*T⁻¹*(V*R)).det/(V₀ᴴ*T₀⁻¹*V₀).det-1‖≤C*(‖T-T₀‖+t) := by
  let j : ℝ := Fintype.card J
  let n := Fintype.card (J⊕J)
  let f := (n.factorial:ℝ)*(n:ℝ)
  let B := 4*f*4^n*(5*j)
  let ε := min (5*j)⁻¹ (2*B)⁻¹
  let C := 2*(f*(4*K^2+4*K*(5*j))*(4*K)^n/η+B)+1
  have hj : 0<j := by unfold j; exact_mod_cast Fintype.card_pos
  have hn : 0<(n:ℝ) := by unfold n; exact_mod_cast Fintype.card_pos
  have hB : 0<B := by unfold B f; positivity
  have hK₀ := zero_le_one.trans hK
  refine ⟨ε,C,lt_min (by positivity) (by positivity),by unfold C f; positivity,?_⟩
  intro l H t ht ht' hH T T₀ hT hT₀ hInv hInv₀ V V₀ hFlat R hR
  have hTube : (5*j)*t≤1 := by
    exact (mul_le_mul_of_nonneg_left (ht'.trans (min_le_left _ _)) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hSmall : j*t≤1/2 := by linarith only [hTube]
  have hV : ‖V-V₀‖≤5*j*t := norm_ginibreCycleRawPairedNormals_sub_flat_of_small_height l H ht hH hSmall
  have hOne : ‖V₀‖=1 := norm_ginibreCycleFlatPairedNormals_eq_one l
  have hV₂ : ‖V‖≤2 := by
    rw [show V=(V-V₀)+V₀ by abel]
    exact (norm_add_le _ _).trans (by rw [hOne]; linarith only [hV,hTube])
  have hV₀₂ : ‖V₀‖≤2 := by rw [hOne]; norm_num
  have hGram : V₀ᴴ*V₀=1 := ginibreCycleFlatPairedNormals_gram l
  have hD : f*(2*2*‖V-V₀‖)*((2:ℝ)^2)^n≤B*t := by
    calc
      _ ≤ f*(2*2*(5*j*t))*((2:ℝ)^2)^n := by gcongr
      _ = _ := by unfold B; norm_num; ring
  have hD' : B*t≤1/2 := by
    refine (mul_le_mul_of_nonneg_left (ht'.trans (min_le_right _ _)) hB.le).trans_eq ?_
    field_simp
  have hBound := norm_det_ginibreNormalizedJacobi_div_sub_one_le T T₀ V V₀ R hT hT₀
    hK (by norm_num : (1:ℝ)≤2) hη hInv hInv₀ hV₂ hV₀₂ hR hGram hFlat (hD.trans hD')
  apply hBound.trans
  let u := ‖T-T₀‖+t
  have hu : 0≤u := by unfold u; positivity
  have hTu : ‖T-T₀‖≤u := le_add_of_nonneg_right ht
  have htu : t≤u := le_add_of_nonneg_left (norm_nonneg _)
  have hV' : ‖V-V₀‖≤5*j*u := hV.trans (mul_le_mul_of_nonneg_left htu (by positivity))
  have hE : f*((2:ℝ)^2*K^2*‖T-T₀‖+2*2*K*‖V-V₀‖)*(K*(2:ℝ)^2)^n≤
      f*(4*K^2+4*K*(5*j))*(4*K)^n*u := by
    calc
      _ ≤ f*((2:ℝ)^2*K^2*u+2*2*K*(5*j*u))*(K*(2:ℝ)^2)^n := by gcongr
      _ = _ := by norm_num; ring
  calc
    _ ≤ 2*(f*(4*K^2+4*K*(5*j))*(4*K)^n*u/η+B*t) := by gcongr
    _ ≤ 2*(f*(4*K^2+4*K*(5*j))*(4*K)^n*u/η+B*u) := by gcongr
    _ = _ - u := by change _=C*u-u; unfold C; ring
    _ ≤ _ := sub_le_self _ hu

end NHBandPoisson
