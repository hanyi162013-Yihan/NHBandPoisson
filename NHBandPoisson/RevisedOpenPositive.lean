module

public import NHBandPoisson.RevisedOpenAxes

/-! Positivity before the mass and table cutoffs. The spectral
determinant and every separate block mark have nonnegative coefficients
for arbitrary positive masses and all forced counts. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedRing NHBandPoisson.ColumnPoly
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ}

def realForm (f : Fiber n) (A : Finset (Fin (n+1))) (k : Fin (n+1)) :=
  f.S k • spectralBlock (f.p k) (f.s k) (f.b k) (Real.sqrt f.q) (mask A k)
    (Fin.cons 0 (leftEdge k)) (Fin.cons 0 (rightEdge k)) (Fin.cons 1 (fun _ ↦ 0))

theorem realForm_pos {f : Fiber n} (h : Model f) (A : Finset (Fin (n+1))) (k : Fin (n+1)) :
    (realForm f A k).PosSemidef := by
  obtain ⟨hp,hs,hps⟩ := h.positive k
  exact (spectralBlock_positive _ _ _ _ _ hp hs hps (h.b_nonneg k)).smul (h.toRowData.S_pos k).le

theorem hermitian_real {f : Fiber n} (h : Model f) (A : Finset (Fin (n+1))) (k : Fin (n+1)) :
    f.hermitian A (Real.sqrt f.q) (f.masked A) k=Complex.ofRealHom.mapMatrix (realForm f A k) := by
  have hm : f.masked A k=f.b k*(mask A k)^2 := by
    by_cases hk : k∈A <;> simp [Fiber.masked,mask,hk]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fiber.hermitian,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,hm,
      Fiber.edgeEntry,pathBlocks,entry_axes,mixed_axes h,realForm,spectralBlock,RingHom.mapMatrix_apply,
      Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Real.sq_sqrt h.radius,
      Complex.ofRealHom_eq_coe,Complex.conj_ofReal,Fiber.b] <;> push_cast <;> ring

theorem Model.spectral_nonneg {f : Fiber n} (h : Model f) (A : Finset (Fin (n+1))) :
    Nonneg (f.spectralPoly A) := by
  have hz : f.q=‖(Real.sqrt f.q:ℂ)‖^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt h.radius]
  have hd := f.hermitian_spectral A _ hz
  rw [show f.hermitian A (Real.sqrt f.q) (f.masked A)=
    (fun k ↦ Complex.ofRealHom.mapMatrix (realForm f A k)) from funext (hermitian_real h A)] at hd
  rw [← map_linearPencil,← RingHom.map_det] at hd
  have he : (linearPencil (realForm f A)).det=f.spectralPoly A := by
    ext d
    have hc := congrArg (fun q : MvPolynomial (Fin (n+1)) ℂ ↦ q.coeff d) hd
    simpa [coeff_map] using hc
  rw [← he]
  exact linearPencil_nonneg_real _ (realForm_pos h A)

theorem Model.marked_nonneg {f : Fiber n} (h : Model f) (i : Fin (n+1)) :
    Nonneg (f.markedPoly i) := by
  have hw (k) : Nonneg (weightedVar f.S k) :=
    (Nonneg.const (h.toRowData.S_pos k).le).mul (Nonneg.var k)
  have hp (k) : (pathBlocks f.p f.s f.x f.t f.q k).positive := by
    obtain ⟨h₁,h₂,h₃⟩ := h.positive k
    exact edgeBlock_positive h₁ h₂ h₃ (mul_nonneg h.radius (h.b_nonneg k))
  have hi : Interval (∅ : Finset (Fin (n+1))) := by simp [Interval]
  exact (hw i).mul (abs_adj_row hw hi hp (by norm_num : (0:ℝ) < 1/16) (by simp)).1

end NHBandPoisson.RevisedOpen
