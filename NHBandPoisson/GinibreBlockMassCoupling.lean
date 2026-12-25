module

public import NHBandPoisson.JointBlockPhaseProfile
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Keeping the block directions fixed, the block-mass deviation
controls the distance to the vector with equal block masses. -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace NHBandPoisson

variable {W L : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin L×Fin W)

def ginibreVectorOfBlockMass (m : Fin L→ℝ) (u : Fin L→Fin W→ℂ) : E :=
  WithLp.toLp 2 (fun i ↦ (Real.sqrt (m i.1):ℂ)*u i.1 i.2)

theorem norm_sq_ginibreVectorOfBlockMass_sub
    (m n : Fin L→ℝ) (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1) :
    ‖ginibreVectorOfBlockMass m u-ginibreVectorOfBlockMass n u‖^2=
      ∑ i,(Real.sqrt (m i)-Real.sqrt (n i))^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin W) : (ginibreVectorOfBlockMass m u-ginibreVectorOfBlockMass n u) (i,j)=
      ((Real.sqrt (m i)-Real.sqrt (n i):ℝ):ℂ)*u i j := by
    change (Real.sqrt (m i):ℂ)*u i j-(Real.sqrt (n i):ℂ)*u i j=_
    rw [Complex.ofReal_sub,sub_mul]
  simp_rw [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
  change (Real.sqrt (m i)-Real.sqrt (n i))^2*directionLengthSq (u i)=_
  rw [hu i,mul_one]

private theorem abs_sqrt_sub_one_le_of_nonneg {s : ℝ} (hs : 0≤s) :
    |Real.sqrt s-1|≤|s-1| := by
  have h : s-1=(Real.sqrt s-1)*(Real.sqrt s+1) := by nlinarith only [Real.sq_sqrt hs]
  rw [h,abs_mul,abs_of_nonneg (by positivity : 0≤Real.sqrt s+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith only [Real.sqrt_nonneg s])

theorem norm_ginibreVectorOfBlockMass_sub_uniform_le
    (hL : 0<L) (m : Fin L→ℝ) (hm : ∀ i,0≤m i) (u : Fin L→Fin W→ℂ)
    (hu : ∀ i,directionLengthSq (u i)=1) {ε : ℝ} (hε : 0≤ε)
    (hMass : ∀ i,|(L:ℝ)*m i-1|≤ε) :
    ‖ginibreVectorOfBlockMass m u-ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u‖≤ε := by
  have hL' : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  let r := Real.sqrt (L:ℝ)
  have hr : 0<r := Real.sqrt_pos.mpr hL'
  have hSq : r^2=(L:ℝ) := Real.sq_sqrt hL'.le
  have hLocal (i : Fin L) : |Real.sqrt (m i)-Real.sqrt ((L:ℝ)⁻¹)|≤ε/r := by
    have hAbs := (abs_sqrt_sub_one_le_of_nonneg (mul_nonneg hL'.le (hm i))).trans (hMass i)
    rw [Real.sqrt_mul hL'.le] at hAbs
    change |r*Real.sqrt (m i)-1|≤ε at hAbs
    rw [Real.sqrt_inv]
    change |Real.sqrt (m i)-r⁻¹|≤ε/r
    apply (le_div_iff₀ hr).mpr
    calc
      |Real.sqrt (m i)-r⁻¹| * r=|(Real.sqrt (m i)-r⁻¹)*r| := by rw [abs_mul,abs_of_pos hr]
      _ = |r*Real.sqrt (m i)-1| := by rw [sub_mul,inv_mul_cancel₀ hr.ne',mul_comm (Real.sqrt _)]
      _ ≤ ε := hAbs
  apply le_of_sq_le_sq _ hε
  rw [norm_sq_ginibreVectorOfBlockMass_sub m _ u hu]
  calc
    _ ≤ ∑ _ : Fin L,(ε/r)^2 := Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs (Real.sqrt (m i)-Real.sqrt ((L:ℝ)⁻¹))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hLocal i) _
    _ = ε^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,hSq]
      field_simp

theorem norm_sub_quadraticForm_le_of_unit_vectors {A : E→L[ℂ] E} (hA : ‖A‖≤1)
    {u v : E} (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖⟪u,A u⟫_ℂ-⟪v,A v⟫_ℂ‖≤2*‖u-v‖ := by
  have h : ⟪u,A u⟫_ℂ-⟪v,A v⟫_ℂ=⟪u-v,A u⟫_ℂ+⟪v,A (u-v)⟫_ℂ := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    ring
  have hU : ‖A u‖≤1 := (A.le_opNorm u).trans (by rw [hu,mul_one]; exact hA)
  have hD : ‖A (u-v)‖≤‖u-v‖ := (A.le_opNorm (u-v)).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (norm_nonneg (u-v)))
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_)
  rw [hv,one_mul,two_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hU) hD

theorem norm_sq_ginibreVectorOfBlockMass (m : Fin L→ℝ) (hm : ∀ i,0≤m i)
    (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1) :
    ‖ginibreVectorOfBlockMass m u‖^2=∑ i,m i := by
  have hZero : ginibreVectorOfBlockMass (fun _ ↦ 0) u=0 := by
    ext i
    simp [ginibreVectorOfBlockMass]
  simpa only [hZero,sub_zero,Real.sqrt_zero,Real.sq_sqrt (hm _)] using norm_sq_ginibreVectorOfBlockMass_sub m (fun _ ↦ 0) u hu

theorem norm_sub_quadraticForm_of_shared_block_directions_le
    {A : E→L[ℂ] E} (hA : ‖A‖≤1) (hL : 0<L)
    (m n : Fin L→ℝ) (hm : ∀ i,0≤m i) (hn : ∀ i,0≤n i) (hm₁ : ∑ i,m i=1) (hn₁ : ∑ i,n i=1)
    (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1)
    {ε₁ ε₂ : ℝ} (hε₁ : 0≤ε₁) (hε₂ : 0≤ε₂)
    (hMass₁ : ∀ i,|(L:ℝ)*m i-1|≤ε₁) (hMass₂ : ∀ i,|(L:ℝ)*n i-1|≤ε₂) :
    let v := ginibreVectorOfBlockMass m u
    let w := ginibreVectorOfBlockMass n u
    ‖⟪v,A v⟫_ℂ-⟪w,A w⟫_ℂ‖≤2*(ε₁+ε₂) := by
  intro v w
  have hV : ‖v‖=1 := by
    have h := (norm_sq_ginibreVectorOfBlockMass m hm u hu).trans hm₁
    change ‖v‖^2=1 at h
    nlinarith only [h,norm_nonneg v]
  have hW : ‖w‖=1 := by
    have h := (norm_sq_ginibreVectorOfBlockMass n hn u hu).trans hn₁
    change ‖w‖^2=1 at h
    nlinarith only [h,norm_nonneg w]
  have hDist : ‖v-w‖≤ε₁+ε₂ := by
    let t := ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u
    have hm' : ‖v-t‖≤ε₁ := norm_ginibreVectorOfBlockMass_sub_uniform_le hL m hm u hu hε₁ hMass₁
    have hn' : ‖w-t‖≤ε₂ := norm_ginibreVectorOfBlockMass_sub_uniform_le hL n hn u hu hε₂ hMass₂
    calc
      _ = ‖(v-t)+(t-w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v-t‖+‖t-w‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev t w]; exact add_le_add hm' hn'
  exact (norm_sub_quadraticForm_le_of_unit_vectors hA hV hW).trans (mul_le_mul_of_nonneg_left hDist (by norm_num))

end NHBandPoisson
