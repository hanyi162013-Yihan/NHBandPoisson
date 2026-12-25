module

public import NHBandPoisson.BulkMeanDensityLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The v64 comparison ring contains four copies of the reference path.
Its size gives a polynomially small finite-volume density error. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def growingDensityReferencePathBlocks (κ : ℝ) (W : ℕ) : ℕ :=
  2*⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊+1

def growingDensityReferenceRingBlocks (κ : ℝ) (W : ℕ) : ℕ :=
  4*growingDensityReferencePathBlocks κ W

theorem growingDensityReferenceRingBlocks_bounds {κ : ℝ} (hκ : 0<κ) {W : ℕ} (hW : 0<W) :
    let L := growingDensityReferenceRingBlocks κ W
    6≤L ∧ (8*κ)*((W:ℝ)*Real.log (2*(W:ℝ)))≤(L:ℝ) ∧
      (L:ℝ)≤(8*κ+12/Real.log 2)*((W:ℝ)*Real.log (2*(W:ℝ))) := by
  intro L
  let l := Real.log (2*(W:ℝ))
  let t := (W:ℝ)*l
  have hW₁ : (1:ℝ)≤W := by exact_mod_cast Nat.succ_le_iff.mpr hW
  have hLog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2≤l := Real.log_le_log (by norm_num) (by linarith)
  have htl : Real.log 2≤t := by
    calc
      _ ≤ l := hl
      _ = 1*l := (one_mul _).symm
      _ ≤ t := mul_le_mul_of_nonneg_right hW₁ (hLog₂.le.trans hl)
  have ht : 0<t := hLog₂.trans_le htl
  have hL : L=4*(2*⌈κ*t⌉₊+1) := by simp [L,growingDensityReferenceRingBlocks,growingDensityReferencePathBlocks,t,l,mul_assoc]
  have hCeilOne : 1≤⌈κ*t⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos hκ ht)
  refine ⟨by rw [hL]; omega,?_⟩
  change (8*κ)*t≤(L:ℝ) ∧ (L:ℝ)≤(8*κ+12/Real.log 2)*t
  rw [hL]
  push_cast
  have hLow := Nat.le_ceil (κ*t)
  have hTop := (Nat.ceil_lt_add_one (mul_nonneg hκ.le ht.le)).le
  have hConst : 12≤(12/Real.log 2)*t := by
    have h := mul_le_mul_of_nonneg_left htl (by positivity : 0≤12/Real.log 2)
    rwa [div_mul_cancel₀ _ hLog₂.ne'] at h
  constructor <;> linarith

theorem exists_growingDensityReferenceRing_density_error {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ K>0, ∃ C>0, ∀ κ≥K, ∀ W : ℕ, 0<W → ∀ z∈bulk δ,
      |(finiteRingDensity W (growingDensityReferenceRingBlocks κ W) z).toReal-
        bulkMeanDensityLimit W z|≤C*(W:ℝ)⁻¹^5 := by
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  refine ⟨641/(8*c),by positivity,C,hC,?_⟩
  intro κ hκ W hW z hz
  have hκ₀ : 0<κ := (show 0<641/(8*c) by positivity).trans_le hκ
  let L := growingDensityReferenceRingBlocks κ W
  let w := (W:ℝ)
  let l := Real.log (2*w)
  have hw : 0<w := by unfold w; positivity
  have hW₁ : 1≤w := by unfold w; exact_mod_cast Nat.succ_le_iff.mpr hW
  have hLog : Real.log w≤l := Real.log_le_log hw (by linarith)
  have hLog₀ : 0≤Real.log w := Real.log_nonneg hW₁
  obtain ⟨hL,hSize,_⟩ := growingDensityReferenceRingBlocks_bounds hκ₀ hW
  have hCL : 641≤8*c*κ := (div_le_iff₀ (by positivity : 0<8*c)).mp hκ |>.trans_eq (mul_comm _ _)
  have hExp : -c*(L:ℝ)/w≤-(641:ℝ)*Real.log w := by
    apply (div_le_iff₀ hw).mpr
    have hPost : (8*κ)*(w*l)≤(L:ℝ) := hSize
    have hOne : (641:ℝ)*Real.log w≤8*c*κ*l :=
      (mul_le_mul_of_nonneg_right hCL hLog₀).trans (mul_le_mul_of_nonneg_left hLog (by positivity))
    have h₁ := mul_le_mul_of_nonneg_left hPost hc.le
    have h₂ := mul_le_mul_of_nonneg_right hOne hw.le
    nlinarith only [h₁,h₂]
  change |(finiteRingDensity W L z).toReal-bulkMeanDensityLimit W z|≤_
  calc
    _ ≤ C*w^636*Real.exp (-c*(L:ℝ)/w) := hRate W hW L hL z hz
    _ ≤ C*w^636*Real.exp (-(641:ℝ)*Real.log w) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = C*w⁻¹^5 := by
      rw [show Real.exp (-(641:ℝ)*Real.log w)=(w^641)⁻¹ by
        rw [neg_mul,Real.exp_neg,show (641:ℝ)=((641:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hw],
        show (641:ℕ)=636+5 from rfl,pow_add,mul_inv_rev,inv_pow]
      calc
        _ = (w^636*(w^636)⁻¹)*(C*(w^5)⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]

end NHBandPoisson
