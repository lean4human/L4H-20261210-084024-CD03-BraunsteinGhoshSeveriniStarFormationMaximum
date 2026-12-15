-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Quantum.Entanglement.GraphDensity.BraunsteinGhoshSeveriniStarRefutation

open Matrix
open D5.S3.Quantum.Entanglement.GraphDensity

private theorem bgsFormation_eq {p q : ℕ} (ρ : Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ) :
    BGSStar.formation ρ = FormationBounds.E_F ρ := by
  unfold BGSStar.formation FormationBounds.E_F
  apply congrArg (sInf : Set ℝ → ℝ)
  apply Set.ext
  intro cost
  change (∃ e : BGSStar.Ensemble ρ, cost = BGSStar.ensembleCost e) ↔
    (∃ e : FormationBounds.Ensemble ρ, cost = FormationBounds.ensembleCost e)
  constructor
  · rintro ⟨e, rfl⟩
    let e' : FormationBounds.Ensemble ρ :=
      ⟨e.N, e.weight, e.nonneg, e.le_one, e.total, e.psi, e.unit, e.average⟩
    exact ⟨e', rfl⟩
  · rintro ⟨e, rfl⟩
    let e' : BGSStar.Ensemble ρ :=
      ⟨e.N, e.weight, e.nonneg, e.le_one, e.total, e.psi, e.unit, e.average⟩
    exact ⟨e', rfl⟩

private theorem bgsSigma_eq {p q : ℕ} (G : SimpleGraph (Fin p × Fin q)) :
    BGSStar.sigma G = BraunsteinGhoshSeveriniStarRefutation.sigma G := by
  unfold BGSStar.sigma BraunsteinGhoshSeveriniStarRefutation.sigma
  unfold BGSStar.degreeSum BraunsteinGhoshSeveriniStarRefutation.degreeSum
  rfl

private theorem bgsStarGraph_eq (p q : ℕ) :
    BGSStar.starGraph p q = BraunsteinGhoshSeveriniStarRefutation.starGraph p q := by
  by_cases h : 0 < p ∧ 0 < q
  · simp only [BGSStar.starGraph, BraunsteinGhoshSeveriniStarRefutation.starGraph, dif_pos h]
  · simp only [BGSStar.starGraph, BraunsteinGhoshSeveriniStarRefutation.starGraph, dif_neg h]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  apply BraunsteinGhoshSeveriniStarRefutation.result
  unfold BraunsteinGhoshSeveriniStarRefutation.claim
  intro p q G hConnected hEdges
  have hBound := h p q G hConnected hEdges
  simp only [bgsFormation_eq, bgsSigma_eq, bgsStarGraph_eq] at hBound
  exact hBound
