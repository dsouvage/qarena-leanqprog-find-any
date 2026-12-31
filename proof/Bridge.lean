import QuantumComputationSpecs.Algorithms.Grover
import Large
import Average
open QuantumComputation.Specs Operator ResourceCounting Real
open scoped NNReal NNRat ENNReal
open Grover (Var)
open Grover.Var (res)
open QProg.Notation
noncomputable section
namespace Arrival
/-! The finite tree expansion in the written proof is an explicit premise
of the last theorem. The definitions use the original upstream types. -/

abbrev Circuit (n m w : ℕ) :=
  OracleDynamicCircuit (Unitary (2 ^ w)) Var w ((n+1)*m)

def program {n m w : ℕ} (c : Circuit n m w) (S : Finset (Fin (2^n))) :=
  qset ;; c.compile QProg.qAssign (groverParallelMarkingOracle m S)

def scored {n : ℕ} (m w : ℕ) (S : Finset (Fin (2^n))) : CostModel (2^w) :=
  CostModel.ofEmbeddedOracle (groverParallelMarkingOracle m S)

def succeeds {n m k w : ℕ} (c : Circuit n m w) : Prop :=
  ∀ S ∈ groverTargetSets n k,
    ⦃ ⊤ ⦄ program c S ⦃ fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝ ⦄

lemma grid_pos {m : ℕ} (h : m ∈ groverGrid) : 0 < m := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  positivity

theorem targets_match (n k : ℕ) : groverTargetSets n k = targets (2^n) k := rfl

/-- The precondition of the upstream Hoare triple forces probability one
of a correct terminating outcome on every unit-trace input. -/
theorem terminal_one {n m k w : ℕ} {c : Circuit n m w} (hc : succeeds (k:=k) c)
    {S} (hS : S ∈ groverTargetSets n k)
    (ρ : CQState (Store Var) (2^w)) (hρ : ρ.trace = 1) :
    expect ((interp (program c S)).toStateFun ρ)
      (fun σ ↦ ⌜∃ x ∈ S, σ res = x.val⌝) = 1 := by
  apply le_antisymm
  · refine (expect_mono le_rfl le_top).trans ?_
    rw [expect_top]
    exact_mod_cast CQState.trace_le_one _
  · have q := hc S hS ρ
    simpa only [expect_top,hρ,NNReal.coe_one] using q

/-- No choice of an embedding can make a syntactic visit free. -/
theorem oracle_price {n m w : ℕ} (S : Finset (Fin (2^n)))
    (reg : QRegister ((n+1)*m) w) (ρ : CQState (Store Var) (2^w)) :
    expectedCost (scored m w S) ((.oracle reg : Circuit n m w).compile
      QProg.qAssign (groverParallelMarkingOracle m S)) ρ = ρ.trace := by
  simp only [OracleDynamicCircuit.compile_oracle,expectedCost_qAssign,scored,
    CostModel.ofEmbeddedOracle_unitaryCost_embedUnitary,Nat.cast_one,mul_one]

theorem loop_lower {d : ℕ} [NeZero d] (M : CostModel d)
    (b : Store Var → Prop) [DecidablePred b] (body : QProg Var d)
    (ρ : CQState (Store Var) d) (l : ℕ) :
    whileRecCost (expectedCost M body) (interp body).toStateFun b l ρ ≤
      expectedCost M (.qWhile b body) ρ := by
  rw [expectedCost_qWhile]
  exact le_iSup (fun j : ℕ => whileRecCost (expectedCost M body)
    (interp body).toStateFun b j ρ) l

/-- The precise interface of the written finite-tree lemma. -/
def PrefixExpansion {n m w : ℕ} (k : ℕ) (c : Circuit n m w) : Prop :=
  succeeds (k:=k) c → ∀ q : Finset (Fin (2^n)) → ℝ≥0,
    (∀ S ∈ groverTargetSets n k, CostBound (scored m w S) (program c S) (q S)) →
    ∀ ε > 0, HasPrefix n m k ε
      ((∑ S ∈ groverTargetSets n k, (q S : ℝ)) / (groverTargetSets n k).card)

theorem find_any {m k n₀ : ℕ} (hm : m ∈ groverGrid) (hk : k ∈ groverGrid)
    (w : ℕ → ℕ) (c : ∀ n, Circuit n m (w n)) (R : ℚ≥0)
    (correct : ∀ n, 1 ≤ n → k ≤ 2^n → succeeds (k:=k) (c n))
    (cost : ∀ n ≥ n₀, k ≤ 2^n → AvgOracleCostBound k
      (scored m (w n)) (program (c n)) ((R:ℝ) * vanillaFindAnyCost n m k))
    (tree : ∀ n ≥ n₀, 1 ≤ n → k ≤ 2^n → PrefixExpansion k (c n)) :
    818310 ≤ ⌈1000000 * (R:ℝ)⌉₊ := by
  apply rounded_lower
  apply strict_ratio (n₀:=n₀) (grid_pos hm) (grid_pos hk)
  intro n hn h1 hN
  obtain ⟨q,hq,ha⟩ := cost n hn hN
  exact ⟨_,ha,tree n hn h1 hN (correct n h1 hN) q hq⟩

#print axioms terminal_one
#print axioms oracle_price
#print axioms loop_lower
#print axioms find_any
end Arrival
