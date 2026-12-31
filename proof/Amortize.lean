import Potential
open Real
noncomputable section
namespace Arrival

lemma price_pos {x : ℝ} (hx : 0 ≤ x) (h : x < 1) : 0 ≤ price x := by
  unfold price
  split
  · exact hx
  · exact b_pos.le.trans (du_lb (by linarith) h)

/-- The quadratic error can be charged to mass instead of the number of rounds. -/
theorem price_control {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) (hr : r < 1) :
    price x * √(1-r^2) ≤ x := by
  have hx1 := hxr.trans_lt hr
  have hr0 := hx.trans hxr
  have tr := posroot hr0 hr
  have tx := posroot hx hx1
  unfold price
  split
  · exact mul_le_of_le_one_right hx (sqrt_le_one.mpr (by nlinarith [sq_nonneg r]))
  next h =>
    have bx : 1/2 ≤ x := by linarith [b_half]
    have w := sqrt_le_sqrt (show 1-r^2 ≤ 1-x^2 by nlinarith)
    unfold du
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right bx tx.le]

theorem price_main {p x : ℝ} (hx : 0 ≤ x) (h : x < 1)
    (hm : x^2 ≤ p) (hp : p ≤ 1) : 2 * price x * √(p-x^2) ≤ p := by
  have hw := sq_sqrt (sub_nonneg.mpr hm)
  have p0 : 0 ≤ p := (sq_nonneg x).trans hm
  unfold price
  split
  · nlinarith [sq_nonneg (x-√(p-x^2))]
  next hxb =>
    have u := posroot hx h
    have ss : 0 ≤ 1-x^2 := by linarith
    have hsq : 1/2 ≤ x^2 := by nlinarith [b_sq,b_pos]
    have aux : 0 ≤ (1+p)*x^2 - p := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+p by linarith)]
    have ab : √(p-x^2) ≤ p*√(1-x^2) := by
      have a : (√(p-x^2))^2 ≤ (p*√(1-x^2))^2 := by
        rw [mul_pow,sq_sqrt ss,hw]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp) aux]
      nlinarith only [a,mul_nonneg p0 u.le,sqrt_nonneg (p-x^2)]
    unfold du
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

/-- One discrete transition. In particular, the overlap need not be monotone. -/
theorem step {p x y u r : ℝ} (hu : 0 ≤ u) (hr : r < 1)
    (hx : 0 ≤ x) (hxr : x ≤ r) (hy : 0 ≤ y) (hyr : y ≤ r)
    (hm : x^2 ≤ p) (hp : p ≤ 1)
    (delta : x-y ≤ 2*u*√(p-x^2) + 2*u^2*√p) :
    potential x - potential y ≤ u*(1+2*u/√(1-r^2))*p := by
  have hx1 := hxr.trans_lt hr
  have p0 := (sq_nonneg x).trans hm
  have tp := price_pos hx hx1
  have tr := posroot (hx.trans hxr) hr
  have sx : x ≤ √p := by
    simpa [sqrt_sq hx] using sqrt_le_sqrt hm
  have pe : price x * √p ≤ p / √(1-r^2) := by
    apply (le_div_iff₀ tr).2
    have w := mul_le_mul_of_nonneg_right ((price_control hx hxr hr).trans sx) (sqrt_nonneg p)
    nlinarith only [w,sq_sqrt p0]
  have m := price_main hx hx1 hm hp
  calc
    _ ≤ price x * (x-y) := tangent hx hx1 hy (hyr.trans_lt hr)
    _ ≤ price x * (2*u*√(p-x^2) + 2*u^2*√p) := mul_le_mul_of_nonneg_left delta tp
    _ = u * (2 * price x * √(p-x^2)) + 2*u^2*(price x * √p) := by ring
    _ ≤ u*p + 2*u^2*(p/√(1-r^2)) := by gcongr
    _ = _ := by ring

theorem telescope {u r : ℝ} (hu : 0 ≤ u) (hr : r < 1) {T : ℕ} (x p : ℕ → ℝ)
    (start : x 0 = r) (finish : x T = 0)
    (chunk : ∀ i < T, 0 ≤ x i ∧ x i ≤ r ∧ 0 ≤ x (i+1) ∧ x (i+1) ≤ r ∧
        (x i)^2 ≤ p i ∧ p i ≤ 1 ∧
        x i - x (i+1) ≤ 2*u*√(p i-(x i)^2) + 2*u^2*√(p i)) :
    potential r ≤ u*(1+2*u/√(1-r^2)) * ∑ i ∈ Finset.range T, p i := by
  have each (i : ℕ) (hi : i ∈ Finset.range T) :
      potential (x i)-potential (x (i+1)) ≤ u*(1+2*u/√(1-r^2))* p i := by
    obtain ⟨a,b',c,d,e,f,g⟩ := chunk i (Finset.mem_range.mp hi)
    exact step hu hr a b' c d e f g
  have tot := Finset.sum_le_sum each
  rw [Finset.sum_range_sub' (fun i => potential (x i)),← Finset.mul_sum,start,finish] at tot
  have e : potential 0 = 0 := by simp [potential,b_pos.le]
  simpa [e] using tot

#print axioms step
#print axioms telescope
end Arrival
