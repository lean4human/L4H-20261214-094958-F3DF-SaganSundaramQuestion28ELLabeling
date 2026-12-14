import Mathlib

open Finset

/-- Proper cumulative cuts of a genuine ordered partition of a nonempty ground set. -/
structure SaganSundaramEL.CutChain (d n : ℕ) where
  nonemptyGround : 0 < n
  cuts : Finset (Finset (Fin n))
  properDivisible : ∀ s ∈ cuts, 0 < s.card ∧ s.card < n ∧ d ∣ s.card
  nested : ∀ s ∈ cuts, ∀ t ∈ cuts, s ⊆ t ∨ t ⊆ s

private theorem saganSundaramEL_cuts_injective {d n : ℕ} :
    Function.Injective (@SaganSundaramEL.CutChain.cuts d n) := by
  intro x y h
  cases x
  cases y
  cases h
  rfl

instance {d n : ℕ} : PartialOrder (SaganSundaramEL.CutChain d n) where
  le x y := y.cuts ⊆ x.cuts
  le_refl _ := Subset.rfl
  le_trans _ _ _ hxy hyz := Subset.trans hyz hxy
  le_antisymm _ _ hxy hyx := saganSundaramEL_cuts_injective (Subset.antisymm hyx hxy)

/-- Reverse inclusion of cuts models adjacent coarsening. The adjoined bottom is
the only element at `n = 0`. For positive `n`, the empty cut chain is the top. -/
abbrev SaganSundaramEL.Omega (d n : ℕ) := WithBot (SaganSundaramEL.CutChain d n)

abbrev SaganSundaramEL.Edge (d n : ℕ) :=
  {e : SaganSundaramEL.Omega d n × SaganSundaramEL.Omega d n // e.1 ⋖ e.2}

/-- The edge list of a saturated chain, with both endpoints specified. -/
inductive SaganSundaramEL.Saturated {d n : ℕ} :
    SaganSundaramEL.Omega d n → SaganSundaramEL.Omega d n →
      List (SaganSundaramEL.Edge d n) → Prop where
  | nil (x : SaganSundaramEL.Omega d n) : Saturated x x []
  | cons {x y z : SaganSundaramEL.Omega d n} (h : x ⋖ y)
      {tail : List (SaganSundaramEL.Edge d n)} :
      Saturated y z tail → Saturated x z (⟨(x, y), h⟩ :: tail)

/-- A single labelling of the covers serves every closed interval. -/
def SaganSundaramEL.HasELLabeling (d n : ℕ) : Prop :=
  ∃ label : SaganSundaramEL.Edge d n → ℕ,
    ∀ x y : SaganSundaramEL.Omega d n, x ≤ y →
      ∃ rising : List (SaganSundaramEL.Edge d n),
        SaganSundaramEL.Saturated x y rising ∧
        (rising.map label).Pairwise (· < ·) ∧
        ∀ other : List (SaganSundaramEL.Edge d n),
          SaganSundaramEL.Saturated x y other → other ≠ rising →
            ¬ (other.map label).Pairwise (· < ·) ∧
            List.Lex (· < ·) (rising.map label) (other.map label)

/-- Sagan and Sundaram, Question 2.8, on page eleven of the third arXiv version. -/
def wishpool_target_prop : Prop :=
  ∀ d m : ℕ, 0 < d → SaganSundaramEL.HasELLabeling d (d * m)
