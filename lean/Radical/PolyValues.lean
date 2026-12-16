import Radical.NormalForm
import Radical.Powers

/-! Positive polynomial values are counted with multiplicity. -/
namespace RadicalSieve
open Polynomial
noncomputable section

def inputs (f : Polynomial ℤ) (Q : ℝ) : Finset ℕ :=
  (bases Q).filter fun q => 1 ≤ f.eval (q : ℤ)

def modulus (f : Polynomial ℤ) (q : ℕ) := (f.eval (q : ℤ)).toNat

def polySum (f : Polynomial ℤ) (Q : ℝ) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :=
  ∑ q ∈ inputs f Q, modulusSum M N z (modulus f q)

namespace Normalized
variable {h : ℕ} {f : Polynomial ℤ} (u : Normalized h f)

def lin (q : ℕ) : ℤ := (u.r : ℤ) * q - u.p
def factor : ℝ := (u.r : ℝ) + |(u.p : ℝ)|
def cap (Q : ℝ) := (u.d : ℝ) * (u.factor * Q) ^ h
def cutoff (Q : ℝ) := (rad u.d : ℝ) * (u.factor * Q)

lemma one_factor : 1 ≤ u.factor :=
  le_add_of_le_of_nonneg (by exact_mod_cast u.rpos) (abs_nonneg _)

lemma one_d : (1 : ℝ) ≤ u.d := by exact_mod_cast u.dpos

lemma one_rad : (1 : ℝ) ≤ rad u.d := by
  have hd := u.dpos
  exact_mod_cast (show 1 ≤ rad u.d from rad_pos (by omega))

lemma cap_large (hh : 1 ≤ h) {Q : ℝ} (hq : 2 ≤ Q) : 2 ≤ u.cap Q := by
  have hu := hq.trans (le_mul_of_one_le_left (by linarith) u.one_factor)
  exact (two_le_pow hu hh).trans (le_mul_of_one_le_left (by linarith [two_le_pow hu hh]) u.one_d)

lemma cutoff_large {Q : ℝ} (hq : 2 ≤ Q) : 1 ≤ u.cutoff Q :=
  one_le_mul_of_one_le_of_one_le u.one_rad
    (one_le_mul_of_one_le_of_one_le u.one_factor (by linarith))

lemma positive_after (q : ℕ) (hq : u.p.natAbs < q) : 0 < f.eval (q : ℤ) := by
  have h₁ : (1 : ℤ) ≤ u.d := by exact_mod_cast u.dpos
  have h₂ : (1 : ℤ) ≤ u.r := by exact_mod_cast u.rpos
  have h₃ : u.p < (q : ℤ) := by omega
  have h₄ : (q : ℤ) ≤ (u.r : ℤ) * q := le_mul_of_one_le_left (by positivity) h₂
  rw [u.value]
  exact mul_pos (by omega) (pow_pos (by linarith) _)

lemma omitted_bound (Q : ℝ) :
    ((bases Q).filter fun q : ℕ => f.eval (q : ℤ) ≤ 0).card ≤ u.p.natAbs := by
  have sub : (bases Q).filter (fun q : ℕ => f.eval (q : ℤ) ≤ 0) ⊆
      Finset.Icc 1 u.p.natAbs := by
    intro q hq
    obtain ⟨hmem, hneg⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmem).1,
      le_of_not_gt fun h => (u.positive_after q h).not_ge hneg⟩
  simpa using Finset.card_le_card sub

lemma value_nat {Q : ℝ} {q : ℕ} (hq : q ∈ inputs f Q) :
    modulus f q = u.d * (u.lin q).natAbs ^ h := by
  have hp := (Finset.mem_filter.mp hq).2
  have he : modulus f q = (f.eval (q : ℤ)).natAbs := by
    unfold modulus
    omega
  rw [he, u.value, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  rfl

lemma lin_bound {Q : ℝ} (hq : 2 ≤ Q) {q : ℕ} (hin : q ∈ inputs f Q) :
    ((u.lin q).natAbs : ℝ) ≤ u.factor * Q := by
  obtain ⟨_, hub⟩ := (mem_bases (by linarith : 0 ≤ Q)).mp (Finset.mem_filter.mp hin).1
  rw [natAbs_real, lin, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), factor, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg _))
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith))

lemma admissible (hh : 1 ≤ h) {Q : ℝ} (hq : 2 ≤ Q) {q : ℕ} (hin : q ∈ inputs f Q) :
    modulus f q ∈ denominators (u.cap Q) (u.cutoff Q) := by
  have hm : 1 ≤ modulus f q := by
    have hp := (Finset.mem_filter.mp hin).2
    unfold modulus
    omega
  apply (mem_denominators (by linarith [u.cap_large hh hq])).mpr
  have hl := u.lin_bound hq hin
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [u.value_nat hin, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl _)
      (Nat.cast_nonneg _)
  · rw [u.value_nat hin]
    apply le_trans (Nat.cast_le.mpr (rad_mul_le _ _))
    rw [Nat.cast_mul, rad_pow _ (by omega : h ≠ 0)]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (rad_le _)).trans hl) (Nat.cast_nonneg _)

lemma lin_inj : Function.Injective u.lin := by
  intro q q' he
  have hr : (u.r : ℤ) ≠ 0 := by have := u.rpos; omega
  exact Int.natCast_inj.mp (mul_left_cancel₀ hr (sub_left_inj.mp he))

lemma collision (hh : 1 ≤ h) {Q : ℝ} {q q' : ℕ} (hq : q ∈ inputs f Q)
    (hq' : q' ∈ inputs f Q) (he : modulus f q = modulus f q') :
    u.lin q = u.lin q' ∨ u.lin q = -u.lin q' := by
  rw [u.value_nat hq, u.value_nat hq'] at he
  exact Int.natAbs_eq_natAbs_iff.mp
    (Nat.pow_left_injective (by omega : h ≠ 0) (Nat.eq_of_mul_eq_mul_left u.dpos he))

include u in
lemma odd_injective (hh : Odd h) (Q : ℝ) :
    Set.InjOn (modulus f) ↑(inputs f Q) := by
  intro q hq q' hq' he
  have hp := (Finset.mem_filter.mp hq).2
  have hp' := (Finset.mem_filter.mp hq').2
  have eq : f.eval (q : ℤ) = f.eval (q' : ℤ) := by
    unfold modulus at he
    omega
  rw [u.value, u.value] at eq
  have hd : (u.d : ℤ) ≠ 0 := by have := u.dpos; omega
  exact u.lin_inj (hh.pow_inj.mp (mul_left_cancel₀ hd eq))

include u in
lemma multiplicity (hh : 1 ≤ h) (Q : ℝ) (b : ℕ) :
    ((inputs f Q).filter fun q => modulus f q = b).card ≤ 2 := by
  let s := (inputs f Q).filter fun q => modulus f q = b
  let sign := fun q => decide (0 ≤ u.lin q)
  have hinj : Set.InjOn sign ↑s := by
    intro i hi j hj eq
    obtain ⟨hi', hei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hej⟩ := Finset.mem_filter.mp hj
    have hs : 0 ≤ u.lin i ↔ 0 ≤ u.lin j := by simpa [sign] using eq
    apply u.lin_inj
    rcases u.collision hh hi' hj' (hei.trans hej.symm) with e|e
    · exact e
    · omega
  have hc : s.card ≤ (Finset.univ : Finset Bool).card :=
    Finset.card_le_card_of_injOn sign (fun _ _ => Finset.mem_univ _) hinj
  simpa using hc

lemma sum_bound (hh : 1 ≤ h) {Q : ℝ} (hq : 2 ≤ Q) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :
    polySum f Q M N z ≤ 2 * ∑ b ∈ denominators (u.cap Q) (u.cutoff Q), modulusSum M N z b := by
  have maps := fun q hq' => u.admissible hh hq (q := q) hq'
  unfold polySum
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  let s := (inputs f Q).filter fun q => modulus f q = b
  have he : (∑ q ∈ s, modulusSum M N z (modulus f q)) =
      ∑ _q ∈ s, modulusSum M N z b := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [he, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u.multiplicity hh Q b)
    (modulus_nonneg _ _ _ _)

end Normalized
end
end RadicalSieve
