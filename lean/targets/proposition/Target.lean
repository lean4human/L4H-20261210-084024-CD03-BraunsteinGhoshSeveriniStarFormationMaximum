import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

noncomputable def BGSStar.rankOneDensity {V : Type*} [Fintype V] (ψ : V → ℂ) :
    Matrix V V ℂ :=
  vecMulVec ψ (star ψ)

noncomputable def BGSStar.partialTraceRight {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- A finite pure-state ensemble with average density matrix `ρ`. -/
structure BGSStar.Ensemble {p q : ℕ}
    (ρ : Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ) where
  N : ℕ
  weight : Fin N → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  le_one : ∀ i, weight i ≤ 1
  total : ∑ i, weight i = 1
  psi : Fin N → ((Fin p × Fin q) → ℂ)
  unit : ∀ i, ∑ x, ‖psi i x‖ ^ 2 = 1
  average : ∑ i, (weight i : ℂ) • BGSStar.rankOneDensity (psi i) = ρ

/-- Von Neumann entropy in bits on Hermitian matrices. -/
noncomputable def BGSStar.entropyBits {p : ℕ} (τ : Matrix (Fin p) (Fin p) ℂ) : ℝ :=
  if hτ : τ.IsHermitian then
    (∑ i, Real.negMulLog (hτ.eigenvalues i)) / Real.log 2
  else 0

noncomputable def BGSStar.ensembleCost {p q : ℕ}
    {ρ : Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ} (e : BGSStar.Ensemble ρ) : ℝ :=
  ∑ i, e.weight i * BGSStar.entropyBits (BGSStar.partialTraceRight (BGSStar.rankOneDensity (e.psi i)))

/-- The infimum of the average reduced-state entropy over finite pure-state ensembles. -/
noncomputable def BGSStar.formation {p q : ℕ}
    (ρ : Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ) : ℝ :=
  sInf {t | ∃ e : BGSStar.Ensemble ρ, t = BGSStar.ensembleCost e}

noncomputable def BGSStar.degreeSum {p q : ℕ} (G : SimpleGraph (Fin p × Fin q)) : ℕ := by
  classical
  exact ∑ v, G.degree v

noncomputable def BGSStar.sigma {p q : ℕ}
    (G : SimpleGraph (Fin p × Fin q)) : Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ := by
  classical
  exact ((1 / (BGSStar.degreeSum G : ℝ) : ℝ) : ℂ) • G.lapMatrix ℂ

def BGSStar.starGraph (p q : ℕ) : SimpleGraph (Fin p × Fin q) :=
  if h : 0 < p ∧ 0 < q then
    SimpleGraph.starGraph (⟨0, h.1⟩, ⟨0, h.2⟩)
  else ⊥

/-- Braunstein–Ghosh–Severini, arXiv:quant-ph/0406165v2, §6, Conjecture 6.7, p. 18. -/
def wishpool_target_prop : Prop :=
  ∀ (p q : ℕ) (G : SimpleGraph (Fin p × Fin q)), G.Connected → G.edgeSet.Nonempty →
    BGSStar.formation (BGSStar.sigma G) ≤ BGSStar.formation (BGSStar.sigma (BGSStar.starGraph p q))
