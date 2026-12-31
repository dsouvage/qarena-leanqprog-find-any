import Frontier
import Mathlib.Algebra.Order.Floor.Ring
open scoped RealInnerProductSpace
open Real
noncomputable section
namespace Arrival

/-- Coordinates of a finite tree synchronised on oracle visits. All history
spaces may be included in the direct sum of the spaces of the frontiers. -/
structure Run (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u δ : ℝ) (T : ℕ) where
  A : ℕ → ℝ
  w : ℕ → E
  z : ℕ → E
  v : ℕ → E
  init : A 0 = 1
  final : A T ≤ δ
  ref : ∀ i < T, ‖w i‖ = 1
  alt : ∀ i < T, ‖z i‖ = 1
  active : ∀ i < T, ‖v i‖^2 ≤ 1
  shift : ∀ i < T, ‖w i-z i‖ ≤ 2*u
  idle : ∀ i < T, A i - ⟪w i,v i⟫ ≤ δ
  change : ∀ i < T, A i - A (i+1) = ⟪w i,v i⟫ - ⟪z i,v i⟫

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {u δ r R : ℝ} {T : ℕ}

def Run.visits (t : Run E u δ T) : ℝ := ∑ i ∈ Finset.range T, ‖t.v i‖^2

theorem Run.lower (t : Run E u δ T) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (hr1 : r < 1) (hd : δ ≤ 1-r) :
    potential r ≤ u * (1+2*u/√(1-r^2)) * t.visits := by
  apply telescope hu hr1 (fun i => clip r δ (t.A i)) (fun i => ‖t.v i‖^2)
  · rw [t.init, clip]
    exact min_eq_left ((show r ≤ 1-δ by linarith).trans (le_max_right _ _))
  · rw [clip, max_eq_left (sub_nonpos.mpr t.final), min_eq_right hr]
  · intro i hi
    obtain ⟨a,b'⟩ := clip_range (A:=t.A i) (δ:=δ) hr
    obtain ⟨c,d⟩ := clip_range (A:=t.A (i+1)) (δ:=δ) hr
    obtain ⟨e,f⟩ := frontier _ _ _ hu hr (t.ref i hi) (t.alt i hi)
      (t.shift i hi) (t.idle i hi) (t.change i hi)
    exact ⟨a, b', c, d, e, t.active i hi, f⟩

def eta : ℝ := 1/10000000
def cap : ℝ := sin (π/2 - eta)

lemma cap_facts : b < cap ∧ cap < 1 ∧ potential cap = 1/4 + π/8 - eta/2 := by
  have eq : arcsin cap = π/2 - eta := by
    unfold cap eta
    exact arcsin_sin (by linarith [pi_gt_three]) (by linarith)
  have hb : b < cap := by
    by_contra! bad
    have t := arcsin_le_arcsin bad
    rw [b_arc,eq] at t
    unfold eta at t
    linarith [pi_gt_three]
  have h : cap < 1 := by
    by_contra! bad
    have t := arcsin_le_arcsin bad
    rw [arcsin_one,eq] at t
    unfold eta at t
    linarith
  refine ⟨hb,h,?_⟩
  simp only [potential, not_le.mpr hb, ↓reduceIte, upper, eq]
  ring

lemma threshold :
    (818309/1000000) * (1+eta) * π/4 < potential cap := by
  rw [cap_facts.2.2,eta]
  linarith only [pi_lt_d6]

lemma cap_nonneg : 0 ≤ cap := (b_pos.trans cap_facts.1).le

/-- A strict bound with no limit or numerical approximation. -/
theorem Run.strict (t : Run E u δ T) (hu : 0 ≤ u)
    (hd : δ ≤ 1-cap) (hsmall : 2*u/√(1-cap^2) ≤ eta)
    (hc : u * t.visits ≤ R * (π/4)) :
    818309/1000000 < R := by
  have h := t.lower hu cap_nonneg cap_facts.2.1 hd
  have h0 : 0 ≤ u * t.visits := mul_nonneg hu
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have k : potential cap ≤ (1+eta) * (R*(π/4)) := calc
    _ ≤ (1+2*u/√(1-cap^2)) * (u*t.visits) := by linarith only [h]
    _ ≤ (1+eta) * (u*t.visits) := mul_le_mul_of_nonneg_right (by linarith) h0
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by unfold eta; norm_num)
  by_contra! bad
  have mono := mul_le_mul_of_nonneg_right bad
    (by unfold eta; positivity : 0 ≤ (1+eta)*π/4)
  linarith only [threshold,k,mono]

theorem rounded_lower (h : 818309/1000000 < R) :
    818310 ≤ ⌈1000000 * R⌉₊ := by
  have x : (818309:ℕ) < ⌈1000000 * R⌉₊ := by
    rw [Nat.lt_ceil]
    push_cast
    linarith
  exact x

theorem published_score :
    ⌈1000000 * ((514159265358979323847:ℚ)/628318530717958647692)⌉₊ = 818310 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    norm_num
  · change 818309 < _
    rw [Nat.lt_ceil]
    norm_num

#print axioms Run.lower
#print axioms Run.strict
#print axioms rounded_lower
#print axioms published_score
end Arrival
