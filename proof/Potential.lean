import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open Real
noncomputable section

namespace Arrival
/-!
A one-variable convex potential for stopping-time lower bounds. The geometric
coordinate is clipped at r < 1 before applying the potential. No per-query
additive error is charged in this proof.
-/
def b : ℝ := √2 / 2
def upper (x : ℝ) : ℝ := 1 / 4 + (arcsin x - π / 4) / 2
def du (x : ℝ) : ℝ := 1 / (2 * √(1 - x^2))
def potential (x : ℝ) : ℝ := if x ≤ b then x^2 / 2 else upper x
def price (x : ℝ) : ℝ := if x ≤ b then x else du x

lemma b_sq : b ^ 2 = 1 / 2 := by
  unfold b
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
lemma b_pos : 0 < b := by unfold b; positivity
lemma b_half : (1:ℝ)/2 < b := by nlinarith [b_sq,b_pos]
lemma b_lt : b < 1 := by nlinarith [b_sq,b_pos]
lemma b_arc : arcsin b = π/4 := by
  change arcsin (√2/2) = _
  rw [← sin_pi_div_four]
  exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
lemma b_upper : upper b = b^2 / 2 := by
  rw [upper, b_arc, b_sq]; ring
lemma b_du : du b = b := by
  have hb := b_pos
  have e : 1 - b^2 = b^2 := by linarith [b_sq]
  rw [du, e, sqrt_sq b_pos.le, div_eq_iff (by positivity : (2:ℝ)*b ≠ 0)]
  nlinarith [b_sq]

lemma tan_sin (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) π) (hy : y ∈ Set.Icc (0:ℝ) π) :
    cos x * (x-y) ≤ sin x - sin y := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sin cos h
       continuous_sin.continuousOn (fun a _ => hasDerivAt_sin a)
    have v := cos_le_cos_of_nonneg_of_le_pi hx.1 (ht.2.le.trans hy.2) ht.1.le
    rw [eq_div_iff (by linarith : y-x ≠ 0)] at he
    nlinarith [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sin cos h
       continuous_sin.continuousOn (fun a _ => hasDerivAt_sin a)
    have v := cos_le_cos_of_nonneg_of_le_pi (hy.1.trans ht.1.le) hx.2 ht.2.le
    rw [eq_div_iff (by linarith : x-y ≠ 0)] at he
    nlinarith [mul_le_mul_of_nonneg_right v (sub_nonneg.mpr h.le)]

lemma posroot {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : 0 < √(1-x^2) := by
  apply Real.sqrt_pos_of_pos
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+x by linarith)]

lemma tangent_upper {x y : ℝ} (hx : 0 ≤ x) (h : x < 1)
    (hy : 0 ≤ y) (g : y < 1) : upper x - upper y ≤ du x * (x-y) := by
  have m := tan_sin (arcsin x) (arcsin y)
    ⟨arcsin_nonneg.mpr hx,by linarith [arcsin_le_pi_div_two x,pi_pos]⟩
    ⟨arcsin_nonneg.mpr hy,by linarith [arcsin_le_pi_div_two y,pi_pos]⟩
  rw [cos_arcsin, sin_arcsin (by linarith) h.le, sin_arcsin (by linarith) g.le] at m
  have t := posroot hx h
  unfold upper du
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma du_lb {x : ℝ} (hx : b ≤ x) (h : x < 1) : b ≤ du x := by
  have f := posroot (b_pos.le.trans hx) h
  have m : √(1-x^2) ≤ b := by
    have r := sqrt_le_sqrt (show 1-x^2 ≤ b^2 by nlinarith [b_sq,b_pos])
    rwa [sqrt_sq b_pos.le] at r
  unfold du
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*√(1-x^2))).2
  nlinarith [mul_le_mul_of_nonneg_left m b_pos.le,b_sq]

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (h : x < 1)
    (hy : 0 ≤ y) (g : y < 1) : potential x - potential y ≤ price x * (x-y) := by
  unfold potential price
  split_ifs with hxb hyb hyb
  · nlinarith [sq_nonneg (x-y)]
  · have t := tangent_upper b_pos.le b_lt hy g
    rw [b_du,b_upper] at t
    nlinarith [sq_nonneg (x-b),mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr (not_le.mp hyb).le)]
  · have t := tangent_upper hx h b_pos.le b_lt
    rw [b_upper] at t
    have d := du_lb (not_le.mp hxb).le h
    nlinarith [sq_nonneg (b-y),mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr hyb)]
  · exact tangent_upper hx h hy g

#print axioms tangent
end Arrival
