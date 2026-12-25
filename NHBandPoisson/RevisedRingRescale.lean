module

public import NHBandPoisson.RevisedRingMultiplicity
public import NHBandPoisson.RevisedRingObservable
public import NHBandPoisson.RevisedRingMeasurable

/-! At fixed masses the forced counts affect the row forms solely
through one rank-one term. Comparing two choices is uniform even at
very small shares, and uses a factor only at the changed blocks. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [Fintype I] {p s β β' c : ℝ}

theorem spectralBlock_compare (z x : ℝ) (u v w : I → ℝ) (hp : 0≤p) (hs : 0≤s)
    (hps : p+s≤1) (hc : 1≤c) (hb : β≤c*β') :
    (c • spectralBlock p s β' z x u v w - spectralBlock p s β z x u v w).PosSemidef := by
  let r := fun i ↦ x * w i - z * (-p * u i + s * v i)
  have he : c • spectralBlock p s β' z x u v w - spectralBlock p s β z x u v w =
      (c-1) • spectralBlock p s 0 z x u v w + (c*β'-β) • vecMulVec r r := by
    ext i j
    simp only [spectralBlock,edgeBlock,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,r]
    ring
  have h : (vecMulVec r r).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star r
  rw [he]
  exact ((spectralBlock_positive z x u v w hp hs hps le_rfl).smul (sub_nonneg.mpr hc)).add
    (h.smul (sub_nonneg.mpr hb))

theorem beta_compare {W l l' : ℕ} {p : ℝ} (hp : 0≤p) (hl : l<W) (hl' : l'<W)
    (hr : ((W-l':ℕ):ℝ) ≤ c*((W-l:ℕ):ℝ)) :
    beta p (((W-l:ℕ):ℝ)/W) ≤ c * beta p (((W-l':ℕ):ℝ)/W) := by
  have hW : 0<W := by omega
  have h₁ : 0 < ((W-l:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hl
  have h₂ : 0 < ((W-l':ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hl'
  unfold beta
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr hp]

variable {W n : ℕ} [NeZero n]

theorem restrictEdges_compare {A B : Square ℝ (n+1)} (h : (c • B - A).PosSemidef) :
    (c • restrictEdges B - restrictEdges A).PosSemidef := by
  have he : restrictEdges (c • B - A) = c • restrictEdges B - restrictEdges A := by
    simp only [restrictEdges,compress,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.submatrix_sub,Matrix.submatrix_smul]
    rfl
  rw [← he]
  exact restrictEdges_positive h

variable {μ : Fin n → ℝ} {l l' : Fin n → ℕ} {z : ℂ}

def unmasked (W : ℕ) (z : ℂ) (μ : Fin n → ℝ) (l : Fin n → ℕ) :=
  sample W z 1 (μ,l)

theorem ambient_compare (hn : 1<n) (hm : ∀ i, 0<μ i)
    (hl : ∀ i, l i<W) (hl' : ∀ i, l' i<W) (hc : 1≤c) (x : ℝ) (i : Fin n)
    (hr : ((W-l' i:ℕ):ℝ) ≤ c*((W-l i:ℕ):ℝ)) :
    let f := unmasked W z μ l
    let g := unmasked W z μ l'
    (c • g.ambient (g.b i*x^2) (Real.sqrt g.q*x) i -
      f.ambient (f.b i*x^2) (Real.sqrt f.q*x) i).PosSemidef := by
  intro f g
  have hS : 0 < f.S i := add_pos (add_pos (hm _) (hm _)) (hm _)
  have hps : f.p i + f.s i ≤ 1 := by
    rw [Profile.p,Profile.s,← add_div,div_le_iff₀ hS,one_mul,Profile.S]
    change μ (i-1) + μ (i+1) ≤ μ (i-1)+μ i+μ (i+1)
    linarith [hm i]
  have hb : f.b i ≤ c*g.b i :=
    beta_compare (div_nonneg (hm i).le hS.le) (hl i) (hl' i) hr
  rw [Profile.ambient_eq (f:=g) hn hm (sq_nonneg _),Profile.ambient_eq (f:=f) hn hm (sq_nonneg _)]
  rw [show g.S i = f.S i from rfl]
  rw [smul_comm c, ← smul_sub]
  exact (spectralBlock_compare _ _ _ _ _ (div_nonneg (hm _).le hS.le)
    (div_nonneg (hm _).le hS.le) hps hc hb).smul hS.le

theorem markForm_compare (hn : 1<n) (hm : ∀ i, 0<μ i)
    (hl : ∀ i, l i<W) (hl' : ∀ i, l' i<W) (hc : 1≤c) (i : Fin n)
    (hr : ((W-l' i:ℕ):ℝ) ≤ c*((W-l i:ℕ):ℝ)) :
    let f := unmasked W z μ l
    let g := unmasked W z μ l'
    (c • g.markForms i - f.markForms i).PosSemidef := by
  intro f g
  apply restrictEdges_compare
  have hp : (c • g.ambient 0 0 i - f.ambient 0 0 i).PosSemidef := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using ambient_compare (z:=z) hn hm hl hl' hc 0 i hr
  have hS : 0 < f.S i := add_pos (add_pos (hm _) (hm _)) (hm _)
  have hξ : (vecMulVec (spectralAxis n) (spectralAxis n)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (spectralAxis n)
  have he : c • g.ambient 1 0 i - f.ambient 1 0 i =
      c • g.ambient 0 0 i - f.ambient 0 0 i + ((c-1)*f.S i) • vecMulVec (spectralAxis n) (spectralAxis n) := by
    have hS' : g.S i = f.S i := rfl
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [spectralAxis,Profile.ambient,border,vecMulVec_apply,hS']
    ring
  rw [he]
  exact hp.add (hξ.smul (mul_nonneg (sub_nonneg.mpr hc) hS.le))

def combined (W : ℕ) (z : ℂ) (μ : Fin n → ℝ) (l : Fin n → ℕ) :=
  (unmasked W z μ l).spectralPoly + (unmasked W z μ l).markPoly

theorem combined_compare (hn : 1<n) (hm : ∀ i, 0<μ i)
    (hl : ∀ i, l i<W) (hl' : ∀ i, l' i<W) {C : Fin n → ℝ} (hc : ∀ i, 1≤C i)
    (hr : ∀ i, ((W-l' i:ℕ):ℝ) ≤ C i*((W-l i:ℕ):ℝ)) (d : Fin n →₀ ℕ) :
    (combined W z μ l).coeff d ≤ (∏ i, C i ^ d i) * (combined W z μ l').coeff d := by
  let f := unmasked W z μ l
  let g := unmasked W z μ l'
  have hspec (i) : (C i • g.spectralForms i - f.spectralForms i).PosSemidef := by
    apply restrictEdges_compare
    simpa only [one_pow,mul_one] using ambient_compare (z:=z) hn hm hl hl' (hc i) 1 i (hr i)
  unfold combined
  rw [← Profile.spectralPoly_eq _ (sq_nonneg _),← Profile.spectralPoly_eq _ (sq_nonneg _),
    ← Profile.markPoly_eq,← Profile.markPoly_eq]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add]
  exact add_le_add (linearPencil_compare (Profile.spectralForms_positive (f:=f) hn hm (sq_nonneg _)) hspec d)
    (linearPencil_compare (Profile.markForms_positive (f:=f) hn hm (sq_nonneg _))
      (fun i ↦ markForm_compare hn hm hl hl' (hc i) i (hr i)) d)

end NHBandPoisson.RevisedRing
