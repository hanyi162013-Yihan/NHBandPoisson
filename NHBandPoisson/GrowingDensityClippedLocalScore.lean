module

public import NHBandPoisson.GrowingDensityClippedMean
public import NHBandPoisson.GrowingDensityClippedPathIBP
public import NHBandPoisson.GrowingDensityScoreTaylor
public import NHBandPoisson.OpenPathSmoothClipCoordinate

/-! For a true homogeneous open path, the interior score is local, and
its clipping agrees with the original coordinates throughout the good box. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem growingDensityOpenPath_interior_localScore {n : ℕ} (q : ℝ) (x : Fin n→ℝ)
    (j : Fin n) (hleft : 0<j.val) (hright : j.val+1<n) :
    openPathEdgeScore (fun _ ↦ q) x j = localScore q
      (x ⟨j.val-1,by omega⟩) (x j) (x ⟨j.val+1,hright⟩) := by
  simp only [openPathEdgeScore,openPathLeftNeighborRatio,openPathRightNeighborRatio,
    dite_eq_left hleft,dite_eq_left hright,localScore]

/-- The clipping used in the two moment identities, indexed relative to the pin. -/
def growingDensityClippedPath {n : ℕ} (pin : ℤ) : ℤ→(Fin n→ℝ)→ℝ :=
  growingDensityExtendPath pin (fun j x ↦ openPathSmoothClipCoordinate 1 (x j))

theorem measurable_growingDensityClippedPath {n : ℕ} (pin i : ℤ) :
    Measurable (growingDensityClippedPath (n:=n) pin i) :=
  measurable_growingDensityExtendPath _ _ (fun _ ↦
    (contDiff_openPathSmoothClipCoordinate 1).continuous.measurable.comp (measurable_pi_apply _)) _

theorem abs_growingDensityClippedPath_le {n : ℕ} (pin i : ℤ) (x : Fin n→ℝ) :
    |growingDensityClippedPath pin i x|≤2 := by
  unfold growingDensityClippedPath
  refine abs_growingDensityExtendPath_le _ _ (by norm_num) (fun j y ↦ ?_) i x
  exact (abs_openPathSmoothClipCoordinate_le (by norm_num : (0:ℝ)<1) (y j)).trans
    (min_le_right _ _ |>.trans_eq (by norm_num))

theorem deriv_growingDensityClippedPath_eq_one {t : ℝ} (ht : |t|<1) :
    deriv (openPathSmoothClipCoordinate 1) t=1 := by
  have hOpen : {u : ℝ | |u|<1} ∈ 𝓝 t :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have hEq : openPathSmoothClipCoordinate 1 =ᶠ[𝓝 t] id :=
    mem_of_superset hOpen (fun _ hu ↦ openPathSmoothClipCoordinate_eq (le_of_lt hu))
  exact hEq.deriv_eq.trans (hasDerivAt_id t).deriv

theorem abs_deriv_growingDensityClippedPath_sub_one_le (t : ℝ) :
    |deriv (openPathSmoothClipCoordinate 1) t-1|≤1 := by
  obtain ⟨h₀,h₁⟩ := deriv_openPathSmoothClipCoordinate_mem_Icc (by norm_num : (0:ℝ)<1) t
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem growingDensityClippedPath_interior_stencil {n : ℕ} (pin : ℤ)
    (x : Fin n→ℝ) (j : Fin n) (hleft : 0<j.val) (hright : j.val+1<n)
    {η : ℝ} (hη : η≤1)
    (hx : ∀ a : Fin n, |(a.val:ℤ)-(j.val:ℤ)|≤1 → |x a|≤η) :
    let i := growingDensityPathOffset pin j
    let Y (a : ℤ) := growingDensityClippedPath pin a x
    Y (i-1)=x ⟨j.val-1,by omega⟩ ∧ Y i=x j ∧ Y (i+1)=x ⟨j.val+1,hright⟩ := by
  let left : Fin n := ⟨j.val-1,by omega⟩
  let right : Fin n := ⟨j.val+1,hright⟩
  let i := growingDensityPathOffset pin j
  have hl : growingDensityPathOffset pin left=i-1 := by
    unfold i growingDensityPathOffset left
    dsimp only
    omega
  have hr : growingDensityPathOffset pin right=i+1 := by
    unfold i growingDensityPathOffset right
    dsimp only
    omega
  have hg (a : Fin n) (ha : |(a.val:ℤ)-(j.val:ℤ)|≤1) :
      growingDensityClippedPath pin (growingDensityPathOffset pin a) x=x a := by
    unfold growingDensityClippedPath
    rw [growingDensityExtendPath_offset]
    exact openPathSmoothClipCoordinate_eq ((hx a ha).trans hη)
  change growingDensityClippedPath pin (i-1) x=x left ∧
    growingDensityClippedPath pin i x=x j ∧ growingDensityClippedPath pin (i+1) x=x right
  rw [← hl,← hr]
  refine ⟨hg left (abs_le.mpr ⟨?_,?_⟩),hg j (by simp),hg right (abs_le.mpr ⟨?_,?_⟩)⟩ <;>
    dsimp [left,right] <;> omega

/-- The first- and second-order score estimates on the same interior clipping
box, with a uniform constant for all path lengths and spectral parameters. -/
theorem exists_growingDensityClippedPath_score_errors :
    ∃ C ≥ (0:ℝ), ∀ {n : ℕ} (q η : ℝ) (pin : ℤ) (x : Fin n→ℝ) (j : Fin n),
      0≤q → q≤1 → 0≤η → η≤1 → 0<j.val → j.val+1<n →
      (∀ a : Fin n, |(a.val:ℤ)-(j.val:ℤ)|≤1 → |x a|≤η) →
      let i := growingDensityPathOffset pin j
      let Y (a : ℤ) := growingDensityClippedPath pin a x
      let S := openPathEdgeScore (fun _ ↦ q) x j
      |growingDensityHessian q Y i-S|≤C*η^2 ∧
        |growingDensityHessian q Y i+growingDensityQuadraticScore Y i-S|≤C*η^3 := by
  obtain ⟨C₁,hC₁,h₁⟩ := exists_localScore_quadratic_error
  obtain ⟨C₂,hC₂,h₂⟩ := exists_growingDensityInteriorScore_cubic_error
  let C := max C₁ C₂
  refine ⟨C,hC₂.trans (le_max_right _ _),?_⟩
  intro n q η pin x j hq hq₁ hη hη₁ hj hj' hx i Y S
  let l : Fin n := ⟨j.val-1,by omega⟩
  let r : Fin n := ⟨j.val+1,hj'⟩
  have hxl : |x l|≤η := hx l (abs_le.mpr ⟨by dsimp [l]; omega,by dsimp [l]; omega⟩)
  have hxj : |x j|≤η := hx j (by simp)
  have hxr : |x r|≤η := hx r (abs_le.mpr ⟨by dsimp [r]; omega,by dsimp [r]; omega⟩)
  obtain ⟨hYl,hYj,hYr⟩ := growingDensityClippedPath_interior_stencil pin x j hj hj' hη₁ hx
  change Y (i-1)=x l at hYl
  change Y i=x j at hYj
  change Y (i+1)=x r at hYr
  have hS : S=localScore q (x l) (x j) (x r) :=
    growingDensityOpenPath_interior_localScore q x j hj hj'
  have hH : growingDensityHessian q Y i =
      2*(1-q)/3*x j+(2*q-1)/9*((x j-x l)+(x j-x r)) := by
    rw [growingDensityHessian,hYl,hYj,hYr]
    ring
  have hQ : growingDensityQuadraticScore Y i=(x r-x l)*(x l+x r-2*x j)/54 := by
    rw [growingDensityQuadraticScore,hYl,hYj,hYr]
  constructor
  · rw [hH,hS,abs_sub_comm]
    exact (h₁ q (x l) (x j) (x r) η hq hq₁ hη hη₁ hxl hxj hxr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [hH,hQ,hS,abs_sub_comm,← sub_sub]
    exact (h₂ q (x l) (x j) (x r) η hq hq₁ hη hη₁ hxl hxj hxr).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Global bounds for the two energy residuals used on the complement of
the good box. The score may be evaluated at either endpoint of the path. -/
theorem growingDensityClippedPath_score_errors_global {n : ℕ} {q : ℝ}
    (hq : 0≤q) (hq₁ : q≤1) (pin : ℤ) (x : Fin (n+1)→ℝ) (j : Fin (n+1)) :
    let i := growingDensityPathOffset pin j
    let Y (a : ℤ) := growingDensityClippedPath pin a x
    let S := openPathEdgeScore (fun _ ↦ q) x j
    |growingDensityHessian q Y i-S|≤6 ∧
      |growingDensityHessian q Y i+growingDensityQuadraticScore Y i-S|≤6 := by
  intro i Y S
  have hY (a : ℤ) : |Y a|≤2 := abs_growingDensityClippedPath_le pin a x
  have hH := growingDensityHessian_abs_le_of_bounded hq hq₁ hY (by norm_num) i
  have hS : |S|≤4 := abs_growingDensity_openPathEdgeScore_le (fun _ ↦ ⟨hq,hq₁⟩) j x
  have hQ : |growingDensityQuadraticScore Y i|≤16/27 := by
    rw [growingDensityQuadraticScore,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤54)]
    have h₁ : |Y (i+1)-Y (i-1)|≤4 := (abs_sub _ _).trans (by linarith [hY (i+1),hY (i-1)])
    have h₂ : |Y (i-1)+Y (i+1)-2*Y i|≤8 := by
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      linarith [hY (i-1),hY (i+1),hY i]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) (by norm_num)).trans_eq ?_
    norm_num
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl |>.trans (by linarith))⟩

end NHBandPoisson
