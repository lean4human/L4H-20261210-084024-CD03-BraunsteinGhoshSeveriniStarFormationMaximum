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

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply BraunsteinGhoshSeveriniStarRefutation.result
  intro p q G hConnected hEdges
  simpa only [bgsFormation_eq] using h p q G hConnected hEdges
