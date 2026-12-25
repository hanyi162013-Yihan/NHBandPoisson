module

public import NHBandPoisson.CrossoverArcSampledPathLimit

/-! Moving the coupling factors into the corresponding fields has an
exact scalar effect on the finite bordered determinant. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology

namespace NHBandPoisson

local notation "PC" => C(unitInterval,ℂ)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

theorem det_crossoverArcEulerCausalBorder_rescaleCoupling
    (r s u v δ : ℂ) (hr : r≠0) (hs : s≠0) (p q : ℕ→ℂ) (n : ℕ) :
    (crossoverArcEulerCausalBorder r s δ (fun j ↦ (v/s)*p j) (fun j ↦ (u/r)*q j) n).det=
      (v/s)*(u/r)*(crossoverArcEulerCausalBorder u v δ p q n).det := by
  let c := v/s
  let e := u/r
  let K : M := Matrix.diagonal ![c,e]
  let p' (j : ℕ) := c*p j
  let q' (j : ℕ) := e*q j
  have hD (j : ℕ) : (Matrix.diagonal ![p' j,q' j]:M)=K*Matrix.diagonal ![p j,q j] := by
    dsimp only [K]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hC : crossoverArcBipartiteCoupling r s*K=crossoverArcBipartiteCoupling u v := by
    have hre : r*e=u := by dsimp only [e]; field_simp
    have hsc : s*c=v := by dsimp only [c]; field_simp
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [crossoverArcBipartiteCoupling,hre,hsc]
  have hY (j : ℕ) :
      crossoverArcEulerTransfer r s δ p' q' j=crossoverArcEulerTransfer u v δ p q j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [crossoverArcEulerTransfer,hD j,← Matrix.mul_assoc (crossoverArcBipartiteCoupling r s),
        hC,ih]
  have hR :
      crossoverArcEulerReadout r s δ p' q' n=K*crossoverArcEulerReadout u v δ p q n := by
    unfold crossoverArcEulerReadout
    simp_rw [hY,hD,Matrix.mul_assoc]
    rw [← Matrix.mul_sum,Matrix.mul_smul]
  change (crossoverArcEulerCausalBorder r s δ p' q' n).det=c*e*_
  rw [det_crossoverArcEulerCausalBorder,det_crossoverArcEulerCausalBorder,hR,Matrix.det_mul]
  have hK : K.det=c*e := by
    dsimp only [K]
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    rfl
  rw [hK]

theorem crossoverArcSampledPathBorder_rescaleCoupling
    (r s u v : ℂ) (hr : r≠0) (hs : s≠0) (d : ℝ) (x : PC×PC) (n : ℕ) :
    crossoverArcSampledPathBorder r s d ((v/s) • x.1,(u/r) • x.2) n =
      (v/s)*(u/r)*crossoverArcSampledPathBorder u v d x n := by
  let t := crossoverArcMeshTime n
  let f (j : ℕ) := crossoverArcSampledPathFields d x (t j)
  have hP (j : ℕ) :
      (crossoverArcSampledPathFields d ((v/s) • x.1,(u/r) • x.2) (t j)).1=(v/s)*(f j).1 := by
    simp only [crossoverArcSampledPathFields,f,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  have hQ (j : ℕ) :
      (crossoverArcSampledPathFields d ((v/s) • x.1,(u/r) • x.2) (t j)).2=(u/r)*(f j).2 := rfl
  unfold crossoverArcSampledPathBorder
  change (crossoverArcEulerCausalBorder r s ((1/(n+1):ℝ):ℂ)
    (fun j ↦ (crossoverArcSampledPathFields d ((v/s) • x.1,(u/r) • x.2) (t j)).1)
    (fun j ↦ (crossoverArcSampledPathFields d ((v/s) • x.1,(u/r) • x.2) (t j)).2) (n+1)).det=
      (v/s)*(u/r)*(crossoverArcEulerCausalBorder u v ((1/(n+1):ℝ):ℂ)
        (fun j ↦ (f j).1) (fun j ↦ (f j).2) (n+1)).det
  rw [funext hP,funext hQ]
  exact det_crossoverArcEulerCausalBorder_rescaleCoupling r s u v _ hr hs
    (fun j ↦ (f j).1) (fun j ↦ (f j).2) (n+1)

theorem tendsto_crossoverArcSampledPathBorder_varyingCoupling
    {r s : ℂ} (hrs : r*s≠0) {u v : ℕ→ℂ} (hu : Tendsto u atTop (𝓝 r))
    (hv : Tendsto v atTop (𝓝 s)) (d : ℝ) (N : ℕ→ℕ) (hN : Tendsto N atTop atTop)
    {x : ℕ→PC×PC} {x₀ : PC×PC} (hX : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ crossoverArcSampledPathBorder (u n) (v n) d (x n) (N n)) atTop
      (𝓝 (crossoverArcPathResponse r s d x₀)) := by
  have hr : r≠0 := left_ne_zero_of_mul hrs
  have hs : s≠0 := right_ne_zero_of_mul hrs
  let c (n : ℕ) := v n/s
  let e (n : ℕ) := u n/r
  let y (n : ℕ) := (c n • (x n).1,e n • (x n).2)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c,div_self hs] using hv.div_const s
  have he : Tendsto e atTop (𝓝 1) := by
    simpa only [e,div_self hr] using hu.div_const r
  have hy : Tendsto y atTop (𝓝 x₀) := by
    have h₁ := hc.smul ((continuous_fst.tendsto x₀).comp hX)
    have h₂ := he.smul ((continuous_snd.tendsto x₀).comp hX)
    simpa only [y,Function.comp_def,one_smul,Prod.mk.eta] using h₁.prodMk_nhds h₂
  have hLimit := tendsto_crossoverArcSampledPathBorder r s hrs d N hN hy
  have hScale : Tendsto (fun n ↦ c n*e n) atTop (𝓝 1) := by
    simpa only [one_mul] using hc.mul he
  have hDiv := hLimit.div hScale one_ne_zero
  rw [div_one] at hDiv
  apply hDiv.congr'
  have hOpen : IsOpen {z : ℂ | z≠0} := isOpen_ne
  filter_upwards [hScale.eventually (hOpen.mem_nhds one_ne_zero)] with n hn
  change c n*e n≠0 at hn
  change crossoverArcSampledPathBorder r s d (y n) (N n)/(c n*e n)=_
  rw [crossoverArcSampledPathBorder_rescaleCoupling r s (u n) (v n) hr hs d (x n) (N n)]
  exact mul_div_cancel_left₀ _ hn

end NHBandPoisson
