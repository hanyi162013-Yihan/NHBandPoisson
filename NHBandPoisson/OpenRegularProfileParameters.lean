module

public import NHBandPoisson.OpenIrregularProfileDensity
public import NHBandPoisson.JointPhaseProjection

/-! The ordinary right-profile regularity condition gives the ratios
and margins required by the aligned overlap estimate. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {n W : ℕ}

def pathPhaseProfileRegular (c : ℝ) (z : ℂ) (t : Fin (n+1) → ℝ) : Prop :=
  (∀ j,0<t j) ∧ OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c (pathLogMassIncrements t)

theorem measurableSet_pathPhaseProfileRegular (c : ℝ) :
    MeasurableSet {p : ℂ × (Fin (n+1) → ℝ) | pathPhaseProfileRegular c p.1 p.2} := by
  let X := ℂ × (Fin (n+1) → ℝ)
  let S : Set X := ⋂ j : Fin (n+1),{p | 0<p.2 j}
  let F (p : X) := (p.1,pathLogMassIncrements p.2)
  have hS : MeasurableSet S := MeasurableSet.iInter (fun j ↦
    measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd))
  have hF : Measurable F := measurable_fst.prodMk (measurable_pathLogMassIncrements.comp measurable_snd)
  have hEq : {p : X | pathPhaseProfileRegular c p.1 p.2}=
      S ∩ F ⁻¹' {p : ℂ × (Fin n → ℝ) | OpenPathScoreRegular (fun _ ↦ ‖p.1‖^2) c p.2} := by
    ext p
    simp [pathPhaseProfileRegular,S,F]
  rw [hEq]
  exact hS.inter (hF (measurableSet_openPathScoreRegular c))

theorem pathLogMassIncrements_const_mul (c : ℝ) (hc : 0<c) (t : Fin (n+1) → ℝ) (ht : ∀ j,0<t j) :
    pathLogMassIncrements (fun j ↦ c*t j)=pathLogMassIncrements t := by
  funext j
  unfold pathLogMassIncrements
  rw [Real.log_mul hc.ne' (ht _).ne',Real.log_mul hc.ne' (ht _).ne']
  ring

theorem pathPhaseProfileRegular_neighborRatios {c : ℝ} {z : ℂ} {t : Fin (n+1) → ℝ}
    (h : pathPhaseProfileRegular c z t) (j : Fin n) :
    t j.succ/t j.castSucc≤20 ∧ t j.castSucc/t j.succ≤20 := by
  have h₁ : pathLogMassIncrements t j≤Real.log 20 := (abs_le.mp (h.2.1 j)).2
  have h₂ : -pathLogMassIncrements t j≤Real.log 20 := by linarith only [(abs_le.mp (h.2.1 j)).1]
  have hE := Real.exp_le_exp.mpr h₁
  have hE' := Real.exp_le_exp.mpr h₂
  rw [pathLogMassIncrements,Real.exp_sub,Real.exp_log (h.1 _),Real.exp_log (h.1 _),Real.exp_log (by norm_num : 0<(20:ℝ))] at hE
  rw [pathLogMassIncrements,neg_sub,Real.exp_sub,Real.exp_log (h.1 _),Real.exp_log (h.1 _),
    Real.exp_log (by norm_num : 0<(20:ℝ))] at hE'
  exact ⟨hE,hE'⟩

theorem openKernelNeighborMass_eq_pathProfileWindow (v : BandVector W (n+1)) (b : Fin (n+1)) :
    openKernelNeighborMass v b=pathProfileWindow (blockMass v) b := by
  unfold openKernelNeighborMass pathProfileWindow
  have h := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=OpenAdjacent b) (blockMass v)
  simp only [Finset.subtype_univ] at h
  rw [h]
  have hR : Finset.univ.filter (OpenAdjacent b)=Finset.univ.filter (fun j ↦ OpenAdjacent j b) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact openAdjacent_comm
  rw [hR]

theorem pathProfileWindow_div_eq_openPathVertexRatio (t : Fin (n+1) → ℝ) (ht : ∀ j,0<t j) (b : Fin (n+1)) :
    pathProfileWindow t b/t b=openPathVertexRatio (pathLogMassIncrements t) b := by
  let v : BandVector 1 (n+1) := fun p ↦ (Real.sqrt (t p.1):ℂ)
  have h : blockMass v=t := by
    funext j
    simp [blockMass,v,Fin.sum_univ_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ht j).le]
  have hR := openKernelNeighborMass_div_eq_openPathVertexRatio v (by rwa [h]) b
  rwa [openKernelNeighborMass_eq_pathProfileWindow,h] at hR

theorem pathPhaseProfileRegular_margins {c : ℝ} {z : ℂ} {t : Fin (n+1) → ℝ}
    (h : pathPhaseProfileRegular c z t) (b : Fin (n+1)) :
    3*‖z‖^2*t b/pathProfileWindow t b≤1-c := by
  have hM := h.2.2 b
  unfold openPathVertexMargin at hM
  rw [← pathProfileWindow_div_eq_openPathVertexRatio t h.1] at hM
  rw [div_div_eq_mul_div] at hM
  linarith only [hM]

theorem pathPhaseProfileRegular_of_smallerMargin {c d : ℝ} {z : ℂ} {t : Fin (n+1) → ℝ}
    (h : pathPhaseProfileRegular c z t) (hd : d≤c) : pathPhaseProfileRegular d z t :=
  ⟨h.1,h.2.1,fun j ↦ hd.trans (h.2.2 j)⟩

end NHBandPoisson
