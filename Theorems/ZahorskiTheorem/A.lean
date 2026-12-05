import Mathlib

/-!
# Zahorski's theorem: statement A (Noether)

Source (Wikipedia, "Zahorski theorem"; Z. Zahorski, Mat. Sbornik 9 (51) (1941), 487–510):
> It states that a necessary and sufficient condition for a subset of the real line to be the set
> of points of non-differentiability of a continuous real-valued function, is that it be the union
> of a G_δ set and a G_δσ set of zero measure.
-/

open MeasureTheory

namespace TuriMath.ZahorskiTheorem.A

/-- `H` is a G_δσ set: a countable union (indexed by `ℕ`) of G_δ subsets of `ℝ`. -/
def IsGdeltaSigma (H : Set ℝ) : Prop :=
  ∃ S : ℕ → Set ℝ, (∀ n, IsGδ (S n)) ∧ H = ⋃ n, S n

/-- **Zahorski's theorem.**

Mapping from the source quote to the Lean:
* "a subset of the real line" ↦ `∀ E : Set ℝ`.
* "a necessary and sufficient condition" ↦ the `↔`; both directions are part of the statement.
* "a continuous real-valued function" ↦ `∃ f : ℝ → ℝ, Continuous f` (continuous on all of `ℝ`).
* "the set of points of non-differentiability" of `f` ↦ `{x | ¬ DifferentiableAt ℝ f x} = E`;
  Mathlib's `DifferentiableAt ℝ f x` for `f : ℝ → ℝ` means a finite derivative exists at `x`.
* "the union of a G_δ set and a G_δσ set" ↦ `∃ G H, … ∧ E = G ∪ H`, with `IsGδ G`
  (Mathlib: countable intersection of open sets) and `IsGdeltaSigma H` (defined above:
  countable union of G_δ sets).
* "of zero measure" ↦ `volume H = 0`, Lebesgue measure on `ℝ`. It qualifies the G_δσ set only,
  as in the source; the G_δ set `G` has no measure condition.
-/
def Statement : Prop :=
  ∀ E : Set ℝ,
    (∃ f : ℝ → ℝ, Continuous f ∧ {x | ¬ DifferentiableAt ℝ f x} = E) ↔
      ∃ G H : Set ℝ, IsGδ G ∧ IsGdeltaSigma H ∧ volume H = 0 ∧ E = G ∪ H

/-! ## Sanity section

`Statement` has no hypotheses of its own beyond the quantified `E`; it is an `↔` between two
conditions on `E`. We check that each side can hold, with a nontrivial `E = {0}`. -/

/-- Left side holds for `E = {0}`: `|x|` is continuous and fails to be differentiable exactly at 0. -/
example : ∃ f : ℝ → ℝ, Continuous f ∧ {x | ¬ DifferentiableAt ℝ f x} = ({0} : Set ℝ) := by
  refine ⟨abs, continuous_abs, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    exact h (differentiableAt_abs hx)
  · rintro rfl
    exact not_differentiableAt_abs_zero

/-- Right side holds for `E = {0}` with the G_δ part carrying everything (`G = {0}`, `H = ∅`). -/
example : ∃ G H : Set ℝ, IsGδ G ∧ IsGdeltaSigma H ∧ volume H = 0 ∧ ({0} : Set ℝ) = G ∪ H :=
  ⟨{0}, ∅, isClosed_singleton.isGδ, ⟨fun _ => ∅, fun _ => IsGδ.empty, by simp⟩, by simp, by simp⟩

/-- Right side holds for `E = {0}` with the null G_δσ part carrying everything (`G = ∅`, `H = {0}`),
so the measure-zero clause is satisfiable by a nonempty `H`. -/
example : ∃ G H : Set ℝ, IsGδ G ∧ IsGdeltaSigma H ∧ volume H = 0 ∧ ({0} : Set ℝ) = G ∪ H :=
  ⟨∅, {0}, IsGδ.empty, ⟨fun _ => {0}, fun _ => isClosed_singleton.isGδ, by simp⟩,
    measure_singleton 0, by simp⟩

end TuriMath.ZahorskiTheorem.A
