module

public import NHBandPoisson.CrossoverArcWindowPairCount
public import NHBandPoisson.CrossoverArcPencilMixedReadout
public import NHBandPoisson.MeasurableRegularRootCount

/-! Measurability of the compact-window arc-pencil count and of the
moving disk count used in its Palm disintegration. -/

@[expose] public noncomputable section

open MeasureTheory Metric Polynomial Set
open scoped BigOperators

namespace NHBandPoisson

theorem continuous_eval_crossoverRingArcPencil {W l : ℕ} (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε : ℂ) :
    Continuous (fun x : BandMatrix W l × ℂ ↦ (crossoverRingArcPencilPolynomial arc x.1 a ε).eval x.2) := by
  simp_rw [eval_crossoverRingArcPencilPolynomial]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i.1∈arc <;> simp [Matrix.sub_apply,hi] <;> fun_prop
  · simp [Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij]
    fun_prop

def crossoverArcWindowEquationCount {W l : ℕ} (arc : Finset (Fin l)) (A : BandMatrix W l)
    (a : Fin l→ℂ) (ε : ℂ) (D : Set ℂ) : ℕ :=
  {u | u∈D ∧ (crossoverRingArcPencilPolynomial arc A a ε).eval u=0}.encard.toNat

theorem measurable_crossoverArcWindowEquationCount {W l : ℕ} (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε : ℂ) {D : Set ℂ} (hD : IsCompact D) :
    Measurable (fun A : BandMatrix W l ↦ crossoverArcWindowEquationCount arc A a ε D) := by
  have h := measurable_encard_of_continuous_equation D hD
    (continuous_eval_crossoverRingArcPencil (W:=W) arc a ε)
    (continuous_const (y:=(1:ℝ)))
  have hN := (Measurable.of_discrete (f:=ENat.toNat)).comp h
  simpa [Function.comp_def,crossoverArcWindowEquationCount] using hN

theorem crossoverArcWindowEquationCount_eq_windowRoots_card {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε : ℂ) (D : Set ℂ)
    (hp : crossoverRingArcPencilPolynomial arc A a ε≠0) :
    crossoverArcWindowEquationCount arc A a ε D=
      (crossoverArcWindowRoots (crossoverRingArcPencilPolynomial arc A a ε) D).card := by
  classical
  let p := crossoverRingArcPencilPolynomial arc A a ε
  have hS : {u : ℂ | u∈D ∧ p.eval u=0}=(crossoverArcWindowRoots p D : Set ℂ) := by
    ext u
    simp only [crossoverArcWindowRoots,Finset.mem_coe,Finset.mem_filter,Multiset.mem_toFinset,
      mem_ofPred_eq]
    change u∈D ∧ p.IsRoot u ↔ u∈p.roots ∧ u∈D
    rw [Polynomial.mem_roots hp]
    exact and_comm
  unfold crossoverArcWindowEquationCount
  rw [hS,Set.encard_coe_eq_coe_finsetCard,ENat.toNat_natCast]

def crossoverArcCompanionEquationCount {W l : ℕ} (arc : Finset (Fin l)) (A : BandMatrix W l)
    (a : Fin l→ℂ) (ε u : ℂ) (δ : ℝ) : ℕ :=
  {w | w∈closedBall (0:ℂ) δ ∧ (crossoverRingArcPencilPolynomial arc A a ε).eval (u+w)=0 ∧
    0<‖w‖}.encard.toNat

set_option maxHeartbeats 600000 in
theorem measurable_crossoverArcCompanionEquationCount {W l : ℕ} (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε : ℂ) (δ : ℝ) :
    Measurable (fun x : BandMatrix W l × ℂ ↦ crossoverArcCompanionEquationCount arc x.1 a ε x.2 δ) := by
  let F (x : (BandMatrix W l × ℂ) × ℂ) :=
    (crossoverRingArcPencilPolynomial arc x.1.1 a ε).eval (x.1.2+x.2)
  have hF : Continuous F := (continuous_eval_crossoverRingArcPencil arc a ε).comp
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add continuous_snd))
  have hN := measurable_encard_of_continuous_equation _ (isCompact_closedBall (0:ℂ) δ) hF
    (continuous_snd.norm : Continuous (fun x : (BandMatrix W l × ℂ) × ℂ ↦ ‖x.2‖))
  exact (Measurable.of_discrete (f:=ENat.toNat)).comp hN

theorem crossoverArcCompanionEquationCount_eq_diskRootFinset_card {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε u : ℂ) (δ : ℝ)
    (hRoot : (crossoverRingArcPencilPolynomial arc A a ε).eval u=0)
    (hSimple : (crossoverRingArcPencilPolynomial arc A a ε).derivative.eval u≠0) :
    let q := crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial arc A a ε) u
    letI := Classical.decPred (fun z : ℂ ↦ ‖z‖≤δ)
    crossoverArcCompanionEquationCount arc A a ε u δ=(q.roots.toFinset.filter (fun z ↦ ‖z‖≤δ)).card := by
  intro qI
  classical
  let p := crossoverRingArcPencilPolynomial arc A a ε
  let q := crossoverArcPinnedCompanionPolynomial p u
  let S := q.roots.toFinset.filter (fun z ↦ ‖z‖≤δ)
  have hq₀ : q.eval 0=1 := eval_zero_crossoverArcPinnedCompanionPolynomial p u hSimple
  have hq : q≠0 := by intro h; simp [h] at hq₀
  have hShift (w : ℂ) := mul_eval_crossoverArcPinnedCompanionPolynomial p u w hRoot hSimple
  have hEq : {w : ℂ | w∈closedBall 0 δ ∧ p.eval (u+w)=0 ∧ 0<‖w‖}=(S : Set ℂ) := by
    ext w
    simp only [mem_ofPred_eq,mem_closedBall,dist_zero_right,S,Finset.mem_coe,Finset.mem_filter,
      Multiset.mem_toFinset,Polynomial.mem_roots hq,Polynomial.IsRoot]
    constructor
    · rintro ⟨hw,hR,hw₀⟩
      have h := (hShift w).trans hR
      exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (norm_pos_iff.mp hw₀))).resolve_left hSimple,hw⟩
    · rintro ⟨hw,hD⟩
      have hw₀ : w≠0 := by rintro rfl; rw [hq₀] at hw; exact one_ne_zero hw
      exact ⟨hD,by rw [← hShift w,hw,mul_zero,mul_zero],norm_pos_iff.mpr hw₀⟩
  unfold crossoverArcCompanionEquationCount
  rw [hEq,Set.encard_coe_eq_coe_finsetCard,ENat.toNat_natCast]

theorem crossoverArcCompanionEquationCount_le_diskRootCount {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε u : ℂ) (δ : ℝ)
    (hRoot : (crossoverRingArcPencilPolynomial arc A a ε).eval u=0)
    (hSimple : (crossoverRingArcPencilPolynomial arc A a ε).derivative.eval u≠0) :
    crossoverArcCompanionEquationCount arc A a ε u δ≤
      crossoverArcDiskRootCount δ (crossoverArcPinnedCompanionPolynomial
        (crossoverRingArcPencilPolynomial arc A a ε) u) := by
  classical
  let q := crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial arc A a ε) u
  let S := q.roots.toFinset.filter (fun z ↦ ‖z‖≤δ)
  have h := crossoverArcCompanionEquationCount_eq_diskRootFinset_card arc A a ε u δ hRoot hSimple
  calc
    _ = S.card := h
    _ = ∑ _z∈S,(1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun z hz ↦ by
      have hz' := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
      exact Nat.one_le_iff_ne_zero.mpr (by rwa [← Polynomial.count_roots,Multiset.count_ne_zero]))

theorem crossoverArcCompanionEquationCount_eq_diskRootCount {W l : ℕ} (arc : Finset (Fin l))
    (A : BandMatrix W l) (a : Fin l→ℂ) (ε u : ℂ) (δ : ℝ)
    (hSep : (crossoverRingArcPencilPolynomial arc A a ε).Separable)
    (hRoot : (crossoverRingArcPencilPolynomial arc A a ε).eval u=0) :
    crossoverArcCompanionEquationCount arc A a ε u δ=
      crossoverArcDiskRootCount δ (crossoverArcPinnedCompanionPolynomial
        (crossoverRingArcPencilPolynomial arc A a ε) u) := by
  classical
  let p := crossoverRingArcPencilPolynomial arc A a ε
  let q := crossoverArcPinnedCompanionPolynomial p u
  let S := q.roots.toFinset.filter (fun z ↦ ‖z‖≤δ)
  have hSimple : p.derivative.eval u≠0 := eval_derivative_ne_zero_of_root_separable hSep hRoot
  have hq₀ : q.eval 0=1 := eval_zero_crossoverArcPinnedCompanionPolynomial p u hSimple
  have hq : q≠0 := by intro h; simp [h] at hq₀
  have hShift (w : ℂ) := mul_eval_crossoverArcPinnedCompanionPolynomial p u w hRoot hSimple
  have hProd : p.comp (X+Polynomial.C u)=(X*Polynomial.C (p.derivative.eval u))*q := by
    apply Polynomial.funext
    intro w
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    rw [mul_assoc,hShift,add_comm]
  have hNz : (X*Polynomial.C (p.derivative.eval u))*q≠0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hSimple)) hq
  have hMultLe (w : ℂ) : q.rootMultiplicity w≤1 := by
    have hM := Polynomial.rootMultiplicity_comp_C_mul_X_add_C p 1 u w isUnit_one
    simp only [Polynomial.C_1,one_mul] at hM
    rw [hProd,Polynomial.rootMultiplicity_mul hNz] at hM
    have hBound := Multiset.nodup_iff_count_le_one.mp (Polynomial.nodup_roots (show p.Separable from hSep)) (w+u)
    rw [Polynomial.count_roots] at hBound
    omega
  have hM : ∀ w∈S,q.rootMultiplicity w=1 := by
    intro w hw
    apply Nat.le_antisymm (hMultLe w)
    have hwIn := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1
    exact Nat.one_le_iff_ne_zero.mpr (by rwa [← Polynomial.count_roots,Multiset.count_ne_zero])
  have hSum : (∑ w∈S,q.rootMultiplicity w)=S.card := by
    rw [Finset.sum_congr rfl hM]
    simp
  exact (crossoverArcCompanionEquationCount_eq_diskRootFinset_card arc A a ε u δ hRoot hSimple).trans
    hSum.symm

end NHBandPoisson
