module

public import NHBandPoisson.RevisedOpenSpread

/-! Identify the covariance of the open increment basis with the
two-neighbor pencil. An endpoint has just one nonzero outward share. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedRing
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def siteFiber (μ : Fin (n+1) → ℝ) (s : Finset (Site W (n+1))) (z : ℂ) :=
  raw W (z,μ,forcedCount s)

theorem site_rows (μ : Fin (n+1) → ℝ) (s : Finset (Site W (n+1))) (z : ℂ) (k : Fin (n+1)) :
    (siteFiber μ s z).a k=(survivingBlockRows s k).card :=
  Nat.sub_sub_self (survivingBlockRows_card_le s k)

variable (a : Fin W) (hμ : ∀ i,0<μ i) (s : Finset (Site W (n+1))) (z : ℂ)

include hμ

theorem site_model : Model (siteFiber μ s z) :=
  physical_model (W:=W) (χ:=fun _ _ ↦ 1) (u:=fun _ ↦ 0) (ω := (z,μ,forcedCount s)) hμ

theorem site_share (k : Fin (n+1)) (e : Fin n) :
    let f := siteFiber μ s z
    openCofactorBondShare a μ k e=f.p k*leftEdge k e+f.s k*rightEdge k e := by
  intro f
  have h : Model f := site_model hμ s z
  rw [openCofactorBondShare,aligned_neighborhood a hμ]
  by_cases hl : k=e.succ
  · subst k
    rw [h.left]
    simp [PathIncident,pathBondOutwardVertex,leftEdge,rightEdge,e.castSucc_lt_succ.ne']
    rfl
  by_cases hr : k=e.castSucc
  · subst k
    rw [h.right]
    simp [PathIncident,pathBondOutwardVertex,leftEdge,rightEdge,hl]
    rfl
  simp [PathIncident,leftEdge,rightEdge,hl,hr]

theorem site_signed (k : Fin (n+1)) (e : Fin n) :
    let f := siteFiber μ s z
    (pathBondLocalSign k e:ℂ)*(openCofactorBondShare a μ k e:ℂ)=
      Complex.ofReal (f.p k*leftEdge k e-f.s k*rightEdge k e) := by
  dsimp only
  rw [site_share a hμ s z]
  have hne := e.castSucc_lt_succ.ne'
  simp only [pathBondLocalSign,leftEdge,rightEdge]
  split_ifs <;> first | (exfalso; grind) | (push_cast; ring)

theorem site_edge (k : Fin (n+1)) (e d : Fin n) :
    let f := siteFiber μ s z
    openCofactorBondMoment a μ k (f.q*f.b k) e d=(f.edgeEntry k e d:ℂ) := by
  intro f
  have hd : (if e=d then (openCofactorBondShare a μ k e:ℂ) else 0)=
      Complex.ofReal (f.p k*leftEdge k e*leftEdge k d+f.s k*rightEdge k e*rightEdge k d) := by
    rw [site_share a hμ s z]
    change (if e=d then Complex.ofReal (f.p k*leftEdge k e+f.s k*rightEdge k e) else 0)=_
    unfold leftEdge rightEdge
    split_ifs <;> first | (exfalso; grind) | (push_cast; ring)
  have hS : openKernelNeighborMass (alignedVector a μ) k=f.S k := aligned_neighborhood a hμ k
  simp only [openCofactorBondMoment,bondLocalMoment,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.diagonal_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    Complex.real_smul,hd,site_signed a hμ s z,Complex.conj_ofReal,hS]
  rw [Fiber.edgeEntry,entry_axes]
  simp only [f,pathBlocks,edgeBlock,Fiber.b]
  push_cast
  ring

end NHBandPoisson.RevisedOpen
