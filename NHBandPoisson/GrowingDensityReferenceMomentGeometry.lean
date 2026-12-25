module

public import NHBandPoisson.GrowingDensityPinnedClippedMoments
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The two logarithmic padding radii fit inside the growing reference
path around both bonds adjacent to its central pin. -/

@[expose] public noncomputable section

open Filter Set

namespace NHBandPoisson

def growingDensityMomentPadding (δ : ℝ) (W : ℕ) : ℕ :=
  ⌈6*Real.log (2*(W:ℝ))/δ⌉₊

theorem growingDensityMomentPadding_ge (δ : ℝ) (W : ℕ) :
    6*Real.log (2*(W:ℝ))/δ≤(growingDensityMomentPadding δ W:ℝ) :=
  Nat.le_ceil _

theorem eventually_growingDensityReferenceMomentPadding_fits {δ κ : ℝ}
    (hδ : 0<δ) (hκ : 0<κ) :
    ∀ᶠ W : ℕ in atTop, 2*growingDensityMomentPadding δ W+3≤⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊ := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  let D := 12/δ+5/Real.log 2
  have hLarge : ∀ᶠ W : ℕ in atTop, D/κ≤(W:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hLarge,eventually_ge_atTop (1:ℕ)] with W hW hW₁
  let w := (W:ℝ)
  let x := Real.log (2*w)
  have hw : 1≤w := by unfold w; exact_mod_cast hW₁
  have hx : Real.log 2≤x := Real.log_le_log (by norm_num) (by unfold w; linarith)
  have hx₀ : 0≤x := hlog.le.trans hx
  have hCeil : (growingDensityMomentPadding δ W:ℝ)<6*x/δ+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hx₀) hδ.le)
  have hD : D≤κ*w := by
    have h := (div_le_iff₀ hκ).mp hW
    linarith
  have hR : κ*w*x≤(⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊:ℝ) := Nat.le_ceil _
  have h5 : 5≤(5/Real.log 2)*x := by
    have h := mul_le_mul_of_nonneg_left hx (div_nonneg (by norm_num : (0:ℝ)≤5) hlog.le)
    exact (show (5:ℝ)=(5/Real.log 2)*Real.log 2 by field_simp [hlog.ne']).le.trans h
  have hLin : 2*(growingDensityMomentPadding δ W:ℝ)+3≤D*x := by
    unfold D
    calc
      _ ≤ 2*(6*x/δ)+5 := by linarith
      _ ≤ 2*(6*x/δ)+(5/Real.log 2)*x := add_le_add le_rfl h5
      _ = _ := by ring
  have hFinal := hLin.trans ((mul_le_mul_of_nonneg_right hD hx₀).trans hR)
  exact_mod_cast hFinal

/-- Both centers use the same two-sided padding. The larger covariance
window and smaller mean window stay strictly away from path endpoints. -/
theorem growingDensityCenteredMomentWindow_interior {n p : ℕ} (r : Fin (n+2))
    (hr : n+1=2*r.val) (hPad : 2*p+3≤r.val)
    {i : ℤ} (hi : i∈({(-1:ℤ),0}:Set ℤ)) (j : ℤ) (hj : (i-j).natAbs<p+p+1) :
    ∃ a : Fin (n+1),growingDensityPathOffset r.val a=j ∧ 0<a.val ∧ a.val+1<n+1 := by
  have hi' : i=-1 ∨ i=0 := by simpa using hi
  have hLo : 0<j+(r.val:ℤ) := by omega
  let a := (j+(r.val:ℤ)).toNat
  have ha : (a:ℤ)=j+(r.val:ℤ) := Int.toNat_of_nonneg hLo.le
  have ha₁ : a+1<n+1 := by omega
  let A : Fin (n+1) := ⟨a,by omega⟩
  refine ⟨A,?_,?_,?_⟩
  · unfold growingDensityPathOffset A
    dsimp only
    omega
  · change 0<a
    omega
  · exact ha₁

theorem growingDensityCenteredMomentWindow_bound {n p : ℕ} (r : Fin (n+2))
    {i : ℤ} (hi : i∈({(-1:ℤ),0}:Set ℤ)) (a : Fin (n+1))
    (ha : (i-growingDensityPathOffset r.val a).natAbs≤p+p+1) :
    (growingDensityPathOffset r.val a).natAbs≤2*p+2 := by
  have hi' : i=-1 ∨ i=0 := by simpa using hi
  omega

theorem exists_growingDensityCenteredIncidentBonds {n : ℕ} (r : Fin (n+2))
    (hr : n+1=2*r.val) (_hR : 0<r.val) :
    ∃ l s : Fin (n+1),
      l.succ=r ∧ s.castSucc=r ∧
      growingDensityPathOffset r.val l=(-1) ∧ growingDensityPathOffset r.val s=0 := by
  let l : Fin (n+1) := ⟨r.val-1,by omega⟩
  let s : Fin (n+1) := ⟨r.val,by omega⟩
  refine ⟨l,s,Fin.ext ?_,Fin.ext rfl,?_,?_⟩
  · simp only [l,Fin.val_succ]
    omega
  · unfold growingDensityPathOffset l
    dsimp only
    omega
  · simp [growingDensityPathOffset,s]

end NHBandPoisson
