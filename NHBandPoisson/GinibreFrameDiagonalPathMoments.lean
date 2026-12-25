module

public import NHBandPoisson.GinibreFrameTangentPathTail
public import Mathlib.MeasureTheory.Order.Lattice

/-! Normalized diagonal prefixes admit fixed exponential moments uniformly in length and width. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (k+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "U" => (K → RingIncrements (n+1))

def ginibreFrameDiagonalPathSize (W : ℝ) (x : U) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
    (fun i ↦ ‖ginibreTangentComponentPath W (Sum.inl i) x‖)

theorem ginibreFrameDiagonalPathSize_nonneg (W : ℝ) (x : U) :
    0≤ginibreFrameDiagonalPathSize W x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
    (fun i ↦ ‖ginibreTangentComponentPath W (Sum.inl i) x‖)
  change ginibreFrameDiagonalPathSize W x=‖ginibreTangentComponentPath W (Sum.inl i) x‖ at hi
  rw [hi]
  exact norm_nonneg _

theorem measurable_ginibreFrameDiagonalPathSize (W : ℝ) :
    Measurable (ginibreFrameDiagonalPathSize (k:=k) (n:=n) W) := by
  let f (i : I) (x : U) := ‖ginibreTangentComponentPath W (Sum.inl i) x‖
  have hf (i : I) : Measurable (f i) :=
    (continuous_ginibreTangentComponentPath W (Sum.inl i)).norm.measurable
  have h := Finset.measurable_sup' (f:=f) Finset.univ_nonempty (fun i _ ↦ hf i)
  convert h using 1
  funext x
  exact (Finset.sup'_apply (s:=Finset.univ) Finset.univ_nonempty f x).symm

theorem abs_ginibreFrameDiagonalPrefix_le (W : ℝ) (hW : 0<W)
    (x : U) (i : I) (j : Fin (n+1)) :
    |∑ b ∈ prefixBonds j, (x (.inl i)).val b/2|≤
      (Real.sqrt ((n+1:ℝ)/W)/2)*ginibreFrameDiagonalPathSize W x := by
  let a := Real.sqrt (W/(n+1:ℝ))
  let s := Real.sqrt ((n+1:ℝ)/W)
  let b := ∑ b ∈ prefixBonds j, (x (.inl i)).val b
  have ha : 0<a := Real.sqrt_pos.2 (by positivity)
  have hs : 0<s := Real.sqrt_pos.2 (by positivity)
  have hAs : s*a=1 := by
    unfold a s
    rw [← Real.sqrt_mul (by positivity),show (n+1:ℝ)/W*(W/(n+1))=1 by field_simp,Real.sqrt_one]
  have hP : |a*b|≤ginibreFrameDiagonalPathSize W x := by
    have h := ContinuousMap.norm_coe_le_norm (ginibreTangentComponentPath W (Sum.inl i) x)
      (quadraticRingSiteTime j)
    have h' : |a*b|≤‖ginibreTangentComponentPath W (Sum.inl i) x‖ := by
      simpa only [ginibreTangentComponentPath,ringIncrementPathReadout_at_site,
        Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,a,b] using h
    exact h'.trans (Finset.le_sup' (s:=Finset.univ)
      (f:=fun i : I ↦ ‖ginibreTangentComponentPath W (Sum.inl i) x‖) (Finset.mem_univ i))
  have h := mul_le_mul_of_nonneg_left hP hs.le
  rw [abs_mul,abs_of_pos ha,← mul_assoc,hAs,one_mul] at h
  rw [← Finset.sum_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by unfold s; ring)

theorem exists_integral_exp_ginibreFrameDiagonalPathSize_le {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hc : 0<c) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W → ∀ n : ℕ,
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      Integrable (fun x ↦ Real.exp (c*ginibreFrameDiagonalPathSize W x)) μ ∧
        (∫ x, Real.exp (c*ginibreFrameDiagonalPathSize W x) ∂μ)≤C := by
  obtain ⟨C₀,hC₀,hMoment⟩ := exists_integral_exp_mul_norm_quadraticRingInterpolatedPathLaw_le hδ hδ' hc
  refine ⟨(k+1:ℝ)*C₀,by positivity,?_⟩
  intro q W hq hq' hW n μ
  let F (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    Real.exp (c*ginibreFrameDiagonalPathSize W x)
  let Z (i : Fin (k+1)) (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    Real.exp (c*‖ginibreTangentComponentPath W (Sum.inl i) x‖)
  have hZ (i : Fin (k+1)) : Integrable (Z i) μ ∧ (∫ x, Z i x ∂μ)≤C₀ := by
    let P := ginibreTangentComponentPath (n:=n) W (Sum.inl i : GinibreHermitianComponent (k+1))
    let f (u : C(unitInterval,ℝ)) := Real.exp (c*‖u‖)
    have hm : Measurable f := (Real.continuous_exp.comp (continuous_norm.const_mul c)).measurable
    have hp : Measurable P := (continuous_ginibreTangentComponentPath W (Sum.inl i)).measurable
    have h := hMoment hq hq' hW (Nat.succ_pos n)
    have hI : Integrable f (μ.map P) := by
      rw [map_ginibreTangentComponentPath]
      exact h.1
    exact ⟨hI.comp_measurable hp,by
      change (∫ x, f (P x) ∂μ)≤C₀
      rw [← integral_map hp.aemeasurable hm.aestronglyMeasurable,map_ginibreTangentComponentPath]
      exact h.2⟩
  have hF : Measurable F := Real.continuous_exp.measurable.comp
    ((measurable_ginibreFrameDiagonalPathSize W).const_mul c)
  have hDom (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :
      F x≤∑ i, Z i x := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (k+1))).Nonempty)
      (fun i ↦ ‖ginibreTangentComponentPath W (Sum.inl i) x‖)
    change ginibreFrameDiagonalPathSize W x=‖ginibreTangentComponentPath W (Sum.inl i) x‖ at he
    unfold F
    rw [he]
    exact Finset.single_le_sum (f:=fun j ↦ Z j x) (fun _ _ ↦ Real.exp_nonneg _) hi
  have hI := integrable_finsetSum _ (fun i (_ : i ∈ Finset.univ) ↦ (hZ i).1)
  have hFI : Integrable F μ := hI.mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hDom x)
  refine ⟨hFI,(integral_mono hFI hI hDom).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ (hZ i).1)]
  refine (Finset.sum_le_sum (fun i _ ↦ (hZ i).2)).trans_eq ?_
  simp [nsmul_eq_mul]

end NHBandPoisson
