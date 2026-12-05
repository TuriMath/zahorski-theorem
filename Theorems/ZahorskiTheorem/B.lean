import Mathlib

/-!
# Zahorski's theorem — statement B (Gauss, blind formalizer)

Source (Wikipedia, "Zahorski theorem", after Z. Zahorski, Mat. Sbornik 9 (51) (1941), 487–510):
> It states that a necessary and sufficient condition for a subset of the real line to be the set of
> points of non-differentiability of a continuous real-valued function, is that it be the union of a
> G_δ set and a G_δσ set of zero measure.

Mapping, one line per part of the quote (B is phrased as elementarily as is still faithful):
* "a subset of the real line"                → `E : Set ℝ`, universally quantified.
* "necessary and sufficient condition"       → the outer `↔`; both directions are part of `Statement`.
* "continuous real-valued function"          → `f : ℝ → ℝ` with `EpsDeltaContinuous f` (ε-δ continuity at every point).
* "points of non-differentiability"          → `x` with `¬ DiffQuotConverges f x`: the difference quotient
                                                 `(f (x+h) - f x) / h` has no finite limit `L` as `h → 0`, `h ≠ 0`.
* "be the set of points of …"                → `∀ x, x ∈ E ↔ ¬ DiffQuotConverges f x` (equality of sets, pointwise).
* "a G_δ set"                                → `⋂ n, U n` with every `U n` open (`U : ℕ → Set ℝ`).
* "a G_δσ set"                               → `⋃ m, ⋂ n, V m n` with every `V m n` open (countable union of G_δ's).
* "of zero measure"                          → Lebesgue measure `volume (⋃ m, ⋂ n, V m n) = 0`
                                                 (applies to the G_δσ part only, as in the quote).
* "the union of"                             → `E = (⋂ n, U n) ∪ ⋃ m, ⋂ n, V m n`.

Countable families are indexed by `ℕ`: an empty intersection is `univ` (open) and an empty union is
`∅ = ⋂ n, ∅` (open), so nothing is lost by using `ℕ`-indexed sequences.
-/

namespace TuriMath.ZahorskiTheorem.B

open MeasureTheory

/-- ε-δ continuity of `f` at every point of `ℝ`. -/
def EpsDeltaContinuous (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε

/-- `f` is differentiable at `x`: the difference quotient `(f (x+h) - f x) / h` tends to some finite
real number `L` as `h → 0` with `h ≠ 0` (written out with ε and δ). -/
def DiffQuotConverges (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ L : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → |(f (x + h) - f x) / h - L| < ε

/-- **Zahorski's theorem.** A set `E ⊆ ℝ` is the set of non-differentiability points of some continuous
`f : ℝ → ℝ` iff `E` is the union of a G_δ set and a Lebesgue-null G_δσ set. -/
def Statement : Prop :=
  ∀ E : Set ℝ,
    (∃ f : ℝ → ℝ, EpsDeltaContinuous f ∧ ∀ x : ℝ, x ∈ E ↔ ¬ DiffQuotConverges f x) ↔
    (∃ (U : ℕ → Set ℝ) (V : ℕ → ℕ → Set ℝ),
      (∀ n, IsOpen (U n)) ∧ (∀ m n, IsOpen (V m n)) ∧
      volume (⋃ m, ⋂ n, V m n) = 0 ∧
      E = (⋂ n, U n) ∪ ⋃ m, ⋂ n, V m n)

/-! ## Sanity section: the hypotheses can all hold at once, and small concrete cases -/

/-- Left side is satisfiable: `E = ∅`, `f = 0` (continuous, differentiable everywhere with `L = 0`). -/
example : ∃ (E : Set ℝ) (f : ℝ → ℝ), EpsDeltaContinuous f ∧ ∀ x : ℝ, x ∈ E ↔ ¬ DiffQuotConverges f x := by
  refine ⟨∅, fun _ => 0, ?_, ?_⟩
  · intro x ε hε
    exact ⟨1, one_pos, fun y _ => by simpa using hε⟩
  · intro x
    simp only [Set.mem_empty_iff_false, false_iff, not_not]
    exact ⟨0, fun ε hε => ⟨1, one_pos, fun h _ _ => by simpa using hε⟩⟩

/-- Right side is satisfiable: `E = ∅` with all open sets empty (the null G_δσ part is `∅`). -/
example : ∃ (E : Set ℝ) (U : ℕ → Set ℝ) (V : ℕ → ℕ → Set ℝ),
    (∀ n, IsOpen (U n)) ∧ (∀ m n, IsOpen (V m n)) ∧
    volume (⋃ m, ⋂ n, V m n) = 0 ∧ E = (⋂ n, U n) ∪ ⋃ m, ⋂ n, V m n :=
  ⟨∅, fun _ => ∅, fun _ _ => ∅, fun _ => isOpen_empty, fun _ _ => isOpen_empty, by simp [Set.iInter_const], by simp [Set.iInter_const]⟩

/-- Concrete case: `f x = x` is differentiable at `x = 3` with `L = 1`
(the quotient is `((3+h) - 3)/h = 1` for every `h ≠ 0`). -/
example : DiffQuotConverges (fun x => x) 3 :=
  ⟨1, fun ε hε => ⟨1, one_pos, fun h hh _ => by
    have : (3 + h - 3) / h = 1 := by rw [add_sub_cancel_left, div_self hh]
    show |(3 + h - 3) / h - 1| < ε
    rw [this, sub_self, abs_zero]; exact hε⟩⟩

/-- Concrete case: `f x = |x|` is NOT differentiable at `0`. For `h = ±δ/2` the quotient is `±1`,
so no single `L` is within `1/2` of both. -/
example : ¬ DiffQuotConverges (fun x => |x|) 0 := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, h⟩ := hL (1 / 2) (by norm_num)
  have hd : 0 < δ / 2 := by positivity
  have h1 := h (δ / 2) hd.ne' (by rw [abs_of_pos hd]; linarith)
  have h2 := h (-(δ / 2)) (neg_ne_zero.mpr hd.ne') (by rw [abs_neg, abs_of_pos hd]; linarith)
  simp only at h1 h2
  have e1 : (|0 + δ / 2| - |(0:ℝ)|) / (δ / 2) = 1 := by
    rw [zero_add, abs_zero, sub_zero, abs_of_pos (by positivity), div_self (by positivity)]
  have e2 : (|0 + -(δ / 2)| - |(0:ℝ)|) / (-(δ / 2)) = -1 := by
    rw [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos (by positivity), div_neg,
      div_self (by positivity)]
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- Concrete case: the singleton `{0}` (the non-differentiability set of `|x|`) is G_δ:
`{0} = ⋂ n, (-1/(n+1), 1/(n+1))`. -/
example : (⋂ n : ℕ, Set.Ioo (-(1 / ((n:ℝ) + 1))) (1 / ((n:ℝ) + 1))) = {0} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
    have := hx n
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h] at hn; linarith [this.1]
    · rw [abs_of_pos h] at hn; linarith [this.2]
  · rintro rfl n
    have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    exact ⟨by linarith, this⟩

end TuriMath.ZahorskiTheorem.B
