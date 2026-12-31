import Track2Grover.UniversalFindAny
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
/-!
The ranked Find-Any score, by @dsouvage. This certificate derives the
QArena integer ceiling from the prior finite lower bound and limit of
Robert Kadlec (Hexagon 2611.01127v2, Apache 2.0 source v1.0.1).
It has no premise about existence of trees or extracted frontiers.
-/
open QuantumComputation.Specs Operator ResourceCounting Real Filter
open Track2Grover
open scoped NNRat Topology
open Grover (Var)
open Grover.Var (res)
open QProg.Notation
noncomputable section
namespace RankedFindAny

/-- The score is the exact rational numerator in units of one millionth. -/
def units (R : ℚ≥0) : ℕ := ⌈1000000 * (R : ℚ)⌉₊

lemma grid_pos {m : ℕ} (h : m ∈ groverGrid) : 0 < m := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  positivity

lemma rounded (R : ℚ≥0) (hr : 1/2 + 1/π ≤ (R:ℝ)) : 818310 ≤ units R := by
  have strict : (818309:ℝ)/1000000 - 1/2 < 1/π := by
    apply (lt_div_iff₀ pi_pos).mpr
    linarith only [pi_lt_d6]
  have t : (818309:ℝ) < 1000000 * (R:ℝ) := by linarith
  change 818309 < ⌈1000000 * (R:ℚ)⌉₊
  rw [Nat.lt_ceil]
  exact_mod_cast t

/-- Our variables stand for the four user-supplied functions. Their types,
the program and the hypotheses are the corresponding frozen declarations.
The non-emptiness condition is unnecessary because a claimed cell is given. -/
theorem lowest_possible
    (cells : ℕ → ℕ → Bool)
    (w : ℕ → ℕ → ℕ → ℕ)
    (C : ∀ n m k : ℕ, OracleDynamicCircuit (Unitary (2 ^ w n m k)) Var
      (w n m k) ((n+1)*m))
    (R : ℕ → ℕ → ℚ≥0)
    (onGrid : ∀ {m k}, cells m k = true → m ∈ groverGrid ∧ k ∈ groverGrid)
    (correct : ∀ {n m k}, 1 ≤ n → cells m k = true → k ≤ 2^n →
      ∀ {S}, S ∈ groverTargetSets n k →
        ⦃ ⊤ ⦄ qset ;; (C n m k).compile QProg.qAssign (groverParallelMarkingOracle m S)
          ⦃ fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝ ⦄)
    (cost : ∀ {m k}, cells m k = true → ∃ n₀ : ℕ, ∀ n ≥ n₀, k ≤ 2^n →
      AvgOracleCostBound k
        (fun S ↦ CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S))
        (fun S ↦ qset ;; (C n m k).compile QProg.qAssign (groverParallelMarkingOracle m S))
        ((R m k:ℝ) * vanillaFindAnyCost n m k))
    {m k : ℕ} (claim : cells m k = true) : 818310 ≤ units (R m k) := by
  obtain ⟨gm,gk⟩ := onGrid claim
  have hm := grid_pos gm
  have hk := grid_pos gk
  obtain ⟨n₀,hcost⟩ := cost claim
  have e : ∀ᶠ n : ℕ in atTop,
      Lower.finiteBound n m k / vanillaFindAnyCost n m k ≤ (R m k:ℝ) := by
    filter_upwards [eventually_ge_atTop (n₀ + k + 1)] with n hn
    have valid : k ≤ 2^n :=
      (show k ≤ n by omega).trans (Nat.lt_two_pow_self (n:=n)).le
    have ok : Lower.Correct (C n m k) k :=
      fun _ hS => correct (show 1 ≤ n by omega) claim valid hS
    have counted : Lower.AvgBound (C n m k) k
        ((R m k:ℝ) * vanillaFindAnyCost n m k) := hcost n (by omega) valid
    apply (div_le_iff₀ (by unfold vanillaFindAnyCost; positivity)).mpr
    exact Universal.finite hm hk valid ok counted
  exact rounded _ (le_of_tendsto (Lower.tendsto_ratio m k hm hk) e)

theorem upper_units :
    ⌈1000000 * ((514159265358979323847:ℚ)/628318530717958647692)⌉₊ = 818310 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    norm_num
  · change 818309 < _
    rw [Nat.lt_ceil]
    norm_num

#print axioms Track2Grover.Universal.finite
#print axioms Track2Grover.Lower.tendsto_ratio
#print axioms lowest_possible
#print axioms upper_units
end RankedFindAny
