import Amortize
import Mathlib.Analysis.InnerProductSpace.Basic
open scoped RealInnerProductSpace
open Real
noncomputable section
namespace Arrival
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The realification of a complex query frontier. Only the active part of the
marked run appears in v. Both reference vectors include all terminal histories. -/
theorem hybrid (w z v : E) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    {u x : ℝ} (hu : 0 ≤ u) (hd : ‖w-z‖ ≤ 2*u)
    (hx : 0 ≤ x) (ha : x ≤ ⟪w,v⟫) :
    x^2 ≤ ‖v‖^2 ∧
    ⟪w,v⟫-⟪z,v⟫ ≤ 2*u*√(‖v‖^2-x^2)+2*u^2*√(‖v‖^2) := by
  let a := ⟪w,v⟫
  have av : a ≤ ‖v‖ := by
    have H := (le_abs_self ⟪w,v⟫).trans (abs_real_inner_le_norm w v)
    simpa [hw] using H
  have a0 : 0 ≤ a := hx.trans ha
  have xa : x ≤ a := ha
  have xv := xa.trans av
  refine ⟨by nlinarith, ?_⟩
  have comp : ‖v-a • w‖^2 = ‖v‖^2-a^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm w v,norm_smul,hw,
      Real.norm_eq_abs,mul_one,sq_abs]
    unfold a
    ring
  have cv : ‖v-a • w‖ ≤ √(‖v‖^2-x^2) := by
    rw [← sqrt_sq (norm_nonneg (v-a • w)),comp]
    apply sqrt_le_sqrt
    nlinarith
  have loss : ⟪w-z,w⟫ ≤ 2*u^2 := by
    have d : ‖w-z‖^2 ≤ (2*u)^2 := by gcongr
    rw [norm_sub_sq_real,hw,hz] at d
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hw,real_inner_comm w z]
    linarith
  have upper : ⟪w-z,v-a • w⟫ ≤ 2*u*√(‖v‖^2-x^2) :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul hd cv (norm_nonneg _) (by positivity))
  have cross := mul_le_mul_of_nonneg_left loss a0
  have mass := mul_le_mul_of_nonneg_right av (by positivity : (0:ℝ) ≤ 2*u^2)
  rw [inner_sub_right,real_inner_smul_right] at upper
  rw [← inner_sub_left,sqrt_sq (norm_nonneg v)]
  linarith only [cross,mass,upper]

def clip (r δ A : ℝ) := min r (max 0 (A-δ))
lemma clip_range {r δ A : ℝ} (hr : 0 ≤ r) :
    0 ≤ clip r δ A ∧ clip r δ A ≤ r :=
  ⟨le_min hr (le_max_left _ _),min_le_left _ _⟩

lemma clip_drop {r δ A B : ℝ} (lt : clip r δ B < clip r δ A) (hr : 0 ≤ r) :
    clip r δ A ≤ A-δ ∧ clip r δ A - clip r δ B ≤ A-B := by
  have p := (clip_range (δ:=δ) (A:=B) hr).1
  have q := (clip_range (δ:=δ) (A:=A) hr).2
  have x := (clip_range (δ:=δ) (A:=B) hr).2
  have a : 0 < A-δ := by
    by_contra! e
    have t : clip r δ A ≤ 0 := (min_le_right _ _).trans (max_le le_rfl e)
    linarith
  have d : clip r δ A ≤ A-δ := (min_le_right _ _).trans (max_le a.le le_rfl)
  have c : B-δ ≤ clip r δ B := by
    have k : max 0 (B-δ) ≤ r := by
      by_contra! bad
      have h : clip r δ B = r := min_eq_left bad.le
      linarith
    exact le_min ((le_max_right _ _).trans k) (le_max_right _ _)
  exact ⟨d, by linarith⟩

/-- The change in total overlap equals the change from querying active histories.
The contribution to the old overlap from all other histories is at most δ. -/
theorem frontier (w z v : E) {u r δ A B : ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hd : ‖w-z‖ ≤ 2*u) (idle : A - ⟪w,v⟫ ≤ δ)
    (change : A-B = ⟪w,v⟫-⟪z,v⟫) :
    (clip r δ A)^2 ≤ ‖v‖^2 ∧
    clip r δ A - clip r δ B ≤ 2*u*√(‖v‖^2-(clip r δ A)^2)+2*u^2*√(‖v‖^2) := by
  have nc := (clip_range (δ:=δ) (A:=A) hr).1
  by_cases h : clip r δ A = 0
  · rw [h]
    refine ⟨by simp, ?_⟩
    have n := (clip_range (δ:=δ) (A:=B) hr).1
    exact le_trans (by linarith : 0-clip r δ B ≤ 0) (by positivity)
  have hle : clip r δ A ≤ A-δ := by
    have ha : 0 < A-δ := by
      by_contra! e
      exact h (le_antisymm ((min_le_right _ _).trans (max_le le_rfl e)) nc)
    exact (min_le_right _ _).trans (max_le ha.le le_rfl)
  have ht := hybrid w z v hw hz hu hd nc (hle.trans (by linarith))
  refine ⟨ht.1, ?_⟩
  rcases le_or_gt (clip r δ A) (clip r δ B) with hab|hab
  · exact (sub_nonpos.mpr hab).trans (by positivity)
  · exact (clip_drop hab hr).2.trans (change.trans_le ht.2)

#print axioms hybrid
#print axioms frontier
end Arrival
