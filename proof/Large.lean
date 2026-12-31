import Score
open Real
noncomputable section
namespace Arrival

def scale (n m k : ℕ) : ℝ := √(((m:ℝ)*k)/2^n)
def spill (n k : ℕ) (ε : ℝ) : ℝ := √((k:ℝ)/2^n) + ε

/-- The prefix may change with the tolerance and the system size. -/
def HasPrefix (n m k : ℕ) (ε Q : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (T : ℕ) (p : Run E (scale n m k) (spill n k ε) T), p.visits ≤ Q

theorem big (m k n₀ : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ n ≥ n₀, 1 ≤ n ∧ k ≤ 2^n ∧ ∃ ε > 0, spill n k ε ≤ 1-cap ∧
      2*scale n m k / √(1-cap^2) ≤ eta := by
  let ε := (1-cap)/2
  have ep : 0 < ε := by unfold ε; linarith [cap_facts.2.1]
  let r := √(1-cap^2)
  have rp : 0 < r := posroot cap_nonneg cap_facts.2.1
  have eta0 : 0 < eta := by unfold eta; norm_num
  let d := min ε (eta*r/2)
  have dp : 0 < d := lt_min ep (by positivity)
  obtain ⟨t,ht⟩ := exists_nat_gt (((m:ℝ)*k)/d^2)
  let n := n₀ + k + t + 1
  have N : n < 2^n := Nat.lt_two_pow_self
  have kn : k ≤ 2^n := (show k ≤ n by unfold n; omega).trans N.le
  have tn : (t:ℝ) ≤ 2^n := by
    exact_mod_cast (show t ≤ n by unfold n; omega).trans N.le
  have l : (m:ℝ)*k/2^n ≤ d^2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [mul_comm (d^2)]
    exact (div_le_iff₀ (by positivity)).mp (ht.le.trans tn)
  have sc : scale n m k ≤ d := sqrt_le_iff.mpr ⟨dp.le,l⟩
  have sp : √((k:ℝ)/2^n) ≤ scale n m k := by
    apply sqrt_le_sqrt
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) h)
      (by positivity)
  refine ⟨n,by unfold n; omega,by unfold n; omega,kn,ε,ep,?_,?_⟩
  · have l' := sp.trans (sc.trans (min_le_left _ _))
    unfold spill
    unfold ε at *
    linarith only [l']
  · apply (div_le_iff₀ rp).mpr
    change 2*scale n m k ≤ eta*r
    linarith only [sc.trans (min_le_right _ _)]

theorem rescale {n m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    scale n m k * √((2^n:ℝ)/(m*k)) = 1 := by
  unfold scale
  rw [← sqrt_mul (by positivity),show ((m:ℝ)*k/2^n) * (2^n/((m:ℝ)*k)) = 1 by
    field_simp, sqrt_one]

theorem strict_ratio {m k n₀ : ℕ} {R : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hyp : ∀ n ≥ n₀, 1 ≤ n → k ≤ 2^n → ∃ Q : ℝ,
      Q ≤ R * (π/4 * √((2^n:ℝ)/(m*k))) ∧ ∀ ε > 0, HasPrefix n m k ε Q) :
    818309/1000000 < R := by
  obtain ⟨n,hn,h1,hnk,ε,ep,sd,ss⟩ := big m k n₀ hm hk
  obtain ⟨Q,hQ,ok⟩ := hyp n hn h1 hnk
  obtain ⟨E,ng,ip,T,p,hp⟩ := ok ε ep
  have s0 : 0 ≤ scale n m k := sqrt_nonneg _
  apply p.strict s0 sd ss
  calc
    _ ≤ scale n m k * (R * (π/4 * √((2^n:ℝ)/(m*k)))) :=
      mul_le_mul_of_nonneg_left (hp.trans hQ) s0
    _ = R * (π/4) * (scale n m k * √((2^n:ℝ)/(m*k))) := by ring
    _ = _ := by rw [rescale hm hk,mul_one]

#print axioms big
#print axioms strict_ratio
end Arrival
