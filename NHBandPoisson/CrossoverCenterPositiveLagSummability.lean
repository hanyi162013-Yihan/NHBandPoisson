module

public import NHBandPoisson.CrossoverCenterPositiveTraceLog
public import NHBandPoisson.GinibreRingInverseSummability

/-! The center positive contraction has a uniformly summable lag
kernel, including the finite-period corrections. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Fin.IntCast

namespace NHBandPoisson

local notation "Entry" => ℤ×ℤ×ℚ
local notation "S₀" => crossoverScalarPositiveEdgeLinearEntries

private theorem sum_norm_list_map_sum_le {I L : Type*} [Fintype I] (s : List L)
    (f : L→I→ℂ) (C : L→ℝ) (h : ∀ u∈s, (∑ i, ‖f u i‖)≤C u) :
    (∑ i, ‖(s.map fun u ↦ f u i).sum‖)≤(s.map C).sum := by
  induction s with
  | nil => simp
  | cons u s ih =>
    simp only [List.map_cons,List.sum_cons]
    calc
      _ ≤ ∑ i, (‖f u i‖+‖(s.map fun v ↦ f v i).sum‖) :=
        Finset.sum_le_sum fun i _ ↦ norm_add_le _ _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (h u List.mem_cons_self) (ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv))

set_option maxHeartbeats 12000000 in
theorem exists_sum_norm_crossoverCenterPositiveTraceLogLag_le :
    ∃ B : ℝ, 0<B ∧ ∀ l : ℕ, 3≤l+1 →
      (∑ h : Fin (l+1), ‖crossoverCenterPositiveTraceLogLag h‖)≤B := by
  obtain ⟨C,r,hC,hr,hr₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric (by norm_num : (0:ℝ)<1)
  let D := C^2*(2*(1-r)⁻¹)
  let w (u v : Entry) : ℂ := ((u.2.2:ℂ)/9)*((v.2.2:ℂ)/9)
  let E := ((S₀).map fun u ↦ ((S₀).map fun v ↦ ‖w u v‖*D).sum).sum
  have hE : 0≤E := by
    unfold E
    apply List.sum_nonneg
    intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    apply List.sum_nonneg
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    unfold D
    positivity
  refine ⟨1+C+E/2,by linarith,?_⟩
  intro l hl
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  let f (i : Fin (l+1)) := G⁻¹ (.inr i) (.inr 0)
  have hf (i : Fin (l+1)) : ‖f i‖≤C*r^(cyclicBlockDistance i 0) :=
    H l hl 0 (by simp) false false i 0
  have hf₀ (i : Fin (l+1)) : ‖f i‖≤C :=
    (hf i).trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hr.le hr₁.le))
  have hs (u v : Entry) :
      (∑ h : Fin (l+1), ‖crossoverCenterScalarPositiveStencilLag u v h‖)≤D := by
    let a : Fin (l+1) := Int.cast (v.2.1-u.1)
    let b : Fin (l+1) := Int.cast (u.2.1-v.1)
    change (∑ h : Fin (l+1), ‖f (h+a)*f (b-h)‖)≤D
    calc
      _ ≤ ∑ h : Fin (l+1), C^2*r^(cyclicBlockDistance (h+a) 0) := by
        apply Finset.sum_le_sum
        intro h _
        rw [norm_mul]
        exact (mul_le_mul (hf (h+a)) (hf₀ (b-h)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      _ = C^2*(∑ h : Fin (l+1), r^(cyclicBlockDistance h 0)) := by
        rw [← Finset.mul_sum]
        exact congrArg (fun z : ℝ ↦ C^2*z)
          (Equiv.sum_comp (Equiv.addRight a) (fun h : Fin (l+1) ↦ r^(cyclicBlockDistance h 0)))
      _ ≤ D := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        simp_rw [cyclicBlockDistance_comm _ (0:Fin (l+1))]
        exact sum_pow_cyclicBlockDistance_le 0 hr.le hr₁
  have hStencil : (∑ h : Fin (l+1), ‖crossoverCenterPositiveWeightedStencil
      (fun u v ↦ crossoverCenterScalarPositiveStencilLag u v h)‖)≤E := by
    apply sum_norm_list_map_sum_le
    intro u _
    apply sum_norm_list_map_sum_le
    intro v _
    simpa only [w,norm_mul,← Finset.mul_sum] using
      (mul_le_mul_of_nonneg_left (hs u v) (norm_nonneg (w u v)))
  let p := (2/81:ℂ)*f 0+(1/648:ℂ)*(f 1+f (-1))
  let q := -(5/81:ℂ)*f 0-(2/81:ℂ)*(f 1+f (-1))
  have hF : ‖f 1+f (-1)‖≤C+C := (norm_add_le _ _).trans (add_le_add (hf₀ _) (hf₀ _))
  have hp : ‖p‖≤(2/81:ℝ)*C+(1/648)*(C+C) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_div,Complex.norm_ofNat,norm_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf₀ _) (by positivity))
      (mul_le_mul_of_nonneg_left hF (by positivity))
  have hq : ‖q‖≤(5/81:ℝ)*C+(2/81)*(C+C) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,norm_div,norm_neg,Complex.norm_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf₀ _) (by positivity))
      (mul_le_mul_of_nonneg_left hF (by positivity))
  have hLocal : (∑ h : Fin (l+1), ‖crossoverCenterPositiveLocalLag (f 0) (f 1) (f (-1)) h‖)≤C := by
    calc
      _ ≤ ∑ h : Fin (l+1), (‖if h=0 then p else 0‖+‖if h=1 then q else 0‖) := by
        exact Finset.sum_le_sum fun h _ ↦ norm_add_le _ _
      _ = ‖p‖+‖q‖ := by
        simp only [apply_ite (norm : ℂ→ℝ),norm_zero,Finset.sum_add_distrib,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      _ ≤ C := by linarith
  calc
    _ ≤ ∑ h : Fin (l+1), (‖crossoverCenterPositiveLocalLag (f 0) (f 1) (f (-1)) h‖+
        ‖crossoverCenterPositiveWeightedStencil (fun u v ↦ crossoverCenterScalarPositiveStencilLag u v h)/2‖) :=
      Finset.sum_le_sum fun h _ ↦ norm_sub_le _ _
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib,norm_div,Complex.norm_ofNat,← Finset.sum_div]
      linarith

end NHBandPoisson
