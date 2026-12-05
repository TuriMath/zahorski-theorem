import Mathlib
import Theorems.ZahorskiTheorem.A
import Theorems.ZahorskiTheorem.B

/-!
# Zahorski's theorem: A ↔ B (Euler)

The two statements are matched piece by piece: continuity, non-differentiability, G_δ,
G_δσ. Neither statement is proved on its own.
-/

open MeasureTheory Filter Topology

namespace TuriMath.ZahorskiTheorem

lemma cont_iff (f : ℝ → ℝ) : Continuous f ↔ B.EpsDeltaContinuous f := by
  rw [Metric.continuous_iff]
  simp only [B.EpsDeltaContinuous, Real.dist_eq]

lemma diff_iff (f : ℝ → ℝ) (x : ℝ) : DifferentiableAt ℝ f x ↔ B.DiffQuotConverges f x := by
  constructor
  · intro hd
    have hf' := hd.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds] at hf'
    refine ⟨deriv f x, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hf' ε hε
    refine ⟨δ, hδ, fun h' h0 hlt => ?_⟩
    have := h (x := h') (by simpa using h0) (by simpa [Real.dist_eq] using hlt)
    simpa [Real.dist_eq, div_eq_inv_mul, smul_eq_mul] using this
  · rintro ⟨L, hL⟩
    refine HasDerivAt.differentiableAt (f' := L) ?_
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hL ε hε
    refine ⟨δ, hδ, fun h' h0 hlt => ?_⟩
    have := h h' (by simpa using h0) (by simpa [Real.dist_eq] using hlt)
    simpa [Real.dist_eq, div_eq_inv_mul, smul_eq_mul] using this

lemma gdelta_iff (G : Set ℝ) : IsGδ G ↔ ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ G = ⋂ n, U n := by
  constructor
  · intro h; exact h.eq_iInter_nat
  · rintro ⟨U, hU, rfl⟩; exact IsGδ.iInter_of_isOpen hU

lemma gds_iff (H : Set ℝ) : A.IsGdeltaSigma H ↔
    ∃ V : ℕ → ℕ → Set ℝ, (∀ m n, IsOpen (V m n)) ∧ H = ⋃ m, ⋂ n, V m n := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    choose V hV hSV using fun m => (gdelta_iff (S m)).1 (hS m)
    exact ⟨V, hV, by simp only [hSV]⟩
  · rintro ⟨V, hV, rfl⟩
    exact ⟨fun m => ⋂ n, V m n, fun m => IsGδ.iInter_of_isOpen (hV m), rfl⟩

/-- Left sides correspond. -/
lemma left_iff (E : Set ℝ) :
    (∃ f : ℝ → ℝ, Continuous f ∧ {x | ¬ DifferentiableAt ℝ f x} = E) ↔
    (∃ f : ℝ → ℝ, B.EpsDeltaContinuous f ∧ ∀ x : ℝ, x ∈ E ↔ ¬ B.DiffQuotConverges f x) := by
  refine exists_congr fun f => and_congr (cont_iff f) ?_
  constructor
  · intro h x
    rw [← h, Set.mem_ofPred_eq, diff_iff]
  · intro h
    ext x
    rw [Set.mem_ofPred_eq, diff_iff, h x]

/-- Right sides correspond. -/
lemma right_iff (E : Set ℝ) :
    (∃ G H : Set ℝ, IsGδ G ∧ A.IsGdeltaSigma H ∧ volume H = 0 ∧ E = G ∪ H) ↔
    (∃ (U : ℕ → Set ℝ) (V : ℕ → ℕ → Set ℝ),
      (∀ n, IsOpen (U n)) ∧ (∀ m n, IsOpen (V m n)) ∧
      volume (⋃ m, ⋂ n, V m n) = 0 ∧
      E = (⋂ n, U n) ∪ ⋃ m, ⋂ n, V m n) := by
  constructor
  · rintro ⟨G, H, hG, hH, hv, rfl⟩
    obtain ⟨U, hU, rfl⟩ := (gdelta_iff G).1 hG
    obtain ⟨V, hV, rfl⟩ := (gds_iff H).1 hH
    exact ⟨U, V, hU, hV, hv, rfl⟩
  · rintro ⟨U, V, hU, hV, hv, rfl⟩
    exact ⟨⋂ n, U n, ⋃ m, ⋂ n, V m n, IsGδ.iInter_of_isOpen hU,
      (gds_iff _).2 ⟨V, hV, rfl⟩, hv, rfl⟩

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA E
    rw [← left_iff, ← right_iff]
    exact hA E
  · intro hB E
    rw [left_iff, right_iff]
    exact hB E

end TuriMath.ZahorskiTheorem
