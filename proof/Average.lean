import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Score

open Finset Real
noncomputable section
namespace Arrival

variable {N m k : ℕ}

def targets (N k : ℕ) : Finset (Finset (Fin N)) := univ.powersetCard k

def seen (x : Fin N) (k : ℕ) : ℝ :=
  ∑ S ∈ targets N k, if x ∈ S then (1:ℝ) else 0

lemma target_pos (hk : k ≤ N) : 0 < (targets N k).card := by
  simpa [targets, card_powersetCard] using Nat.choose_pos hk

lemma seen_same (x y : Fin N) (k : ℕ) : seen x k = seen y k := by
  let e := Equiv.swap x y
  let f := fun s : Finset (Fin N) => s.map e.toEmbedding
  have keep : ∀ s ∈ targets N k, f s ∈ targets N k := by
    intro s hs
    simp only [targets,mem_powersetCard,f,card_map,subset_univ,true_and] at *
    exact hs
  have inv : ∀ s ∈ targets N k, f (f s) = s := by
    intro s _
    ext i
    simp only [f,mem_map_equiv]
    simp [e]
  unfold seen
  apply sum_nbij' f f keep keep inv inv
  intro s _
  simp only [f,mem_map_equiv]
  simp [e]

theorem seen_exact (x : Fin N) (k : ℕ) :
    seen x k = (targets N k).card * ((k:ℝ)/N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt x.isLt
  have all : (N:ℝ) * seen x k = ((targets N k).card:ℝ) * k := calc
    _ = ∑ _i : Fin N, seen x k := by simp
    _ = ∑ i : Fin N, seen i k := sum_congr rfl fun i _ => seen_same x i k
    _ = ∑ S ∈ targets N k, ∑ i : Fin N, if i ∈ S then (1:ℝ) else 0 :=
      sum_comm
    _ = ∑ _S ∈ targets N k, (k:ℝ) := by
      apply sum_congr rfl
      intro S hS
      have t : S.card = k := (mem_powersetCard.mp hS).2
      simp [t]
    _ = _ := by simp
  rw [← mul_div_assoc,eq_div_iff hN.ne',mul_comm]
  exact all

/-- A repeated or unused parallel address does not have to be removed. -/
theorem address_count (x : Fin m → Fin N) (k : ℕ) :
    (∑ S ∈ targets N k, if ∃ i, x i ∈ S then (1:ℝ) else 0)
      ≤ (targets N k).card * ((m:ℝ)*k/N) := by
  calc
    _ ≤ ∑ S ∈ targets N k, ∑ i, if x i ∈ S then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro S _
      split
      · rename_i h
        obtain ⟨i,hi⟩ := h
        have s := single_le_sum (f:=fun j => if x j ∈ S then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) (mem_univ i)
        simpa only [hi,↓reduceIte] using s
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ = ∑ i, seen (x i) k := sum_comm
    _ = _ := by
      simp only [seen_exact,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

/-- A single terminal label can win on at most k/N of the targets. -/
theorem terminal_count (a : ℤ) (N k : ℕ) :
    (∑ S ∈ targets N k, if ∃ x ∈ S, a = x.val then (1:ℝ) else 0)
      ≤ (targets N k).card * ((k:ℝ)/N) := by
  by_cases h : ∃ x : Fin N, a = x.val
  · obtain ⟨x,rfl⟩ := h
    rw [← seen_exact x k]
    apply sum_le_sum
    intro S _
    split
    · rename_i h
      obtain ⟨y,hy,e⟩ := h
      have he : x = y := Fin.ext (by exact_mod_cast e)
      simp [he,hy]
    · split <;> norm_num
  · have z : ∀ S : Finset (Fin N), ¬∃ x ∈ S, a = x.val := by
      rintro S ⟨x,_,e⟩
      exact h ⟨x,e⟩
    simp only [z,↓reduceIte,sum_const_zero]
    positivity
#print axioms seen_exact
#print axioms address_count
#print axioms terminal_count
end Arrival
