import Radical.PolyValues

namespace RadicalSieve
open Polynomial
noncomputable section

/-- The ratios in the definition of the large sieve constant. -/
def ratios (f : Polynomial ℤ) (Q : ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ (M : ℤ) (z : ℤ → ℂ), 0 < energy M N z ∧
    v = polySum f Q M N z / energy M N z}

def delta (f : Polynomial ℤ) (Q : ℝ) (N : ℕ) : ℝ := sSup (ratios f Q N)

lemma ratios_nonempty (f : Polynomial ℤ) (Q : ℝ) {N : ℕ} (hn : 0 < N) :
    (ratios f Q N).Nonempty := by
  refine ⟨_, 0, fun _ => 1, ?_, rfl⟩
  simpa [energy, mass, coeff] using hn

lemma Normalized.cap_identity {h : ℕ} {f : Polynomial ℤ} (u : Normalized h f)
    (hh : 1 ≤ h) {Q : ℝ} (hq : 0 < Q) (ε : ℝ) :
    u.cap Q ^ (1 + ε / h) * u.cutoff Q =
      (u.cap 1 ^ (1 + ε / h) * u.cutoff 1) * Q ^ ((h:ℝ) + 1 + ε) := by
  have hf := u.one_factor
  have hf0 : 0 < u.factor := by linarith
  have e : u.cap Q = u.cap 1 * Q ^ h := by
    simp only [Normalized.cap, mul_one, mul_pow]
    ring
  have e' : u.cutoff Q = u.cutoff 1 * Q := by
    simp only [Normalized.cutoff, mul_one]
    ring
  have pos : 0 ≤ u.cap 1 := by unfold Normalized.cap; positivity
  rw [e, e', Real.mul_rpow pos (by positivity), ← power_exponent hq hh ε]
  ring

/-- Corollary 4 for all positive-leading-coefficient members of the exceptional class.
Both the uniform inequality and the actual supremum are controlled. -/
theorem linear_power_poly_large_sieve (hV : TruncatedVojtaMovingTargets)
    (h : ℕ) (hh : 2 ≤ h) (f : Polynomial ℤ) (hf : Exceptional h f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ N : ℕ, 0 < N →
      (∀ (M : ℤ) (z : ℤ → ℂ), polySum f Q M N z ≤
        C * (N + Q ^ ((h:ℝ) + 1 + ε)) * energy M N z) ∧
      BddAbove (ratios f Q N) ∧ delta f Q N ≤ C * (N + Q ^ ((h:ℝ) + 1 + ε)) := by
  have hp : 1 ≤ h := by omega
  obtain ⟨u⟩ := hf.normalize
  obtain ⟨C,hc,main⟩ := radical_large_sieve hV (ε/h) (by positivity)
  let K := u.cap 1 ^ (1 + ε/h) * u.cutoff 1
  let L := max 1 K
  have hL : 1 ≤ L := le_max_left _ _
  have hLp := zero_lt_one.trans_le hL
  refine ⟨2 * C * L, by positivity, ?_⟩
  intro Q hQ N hn
  have qp : 0 < Q := by linarith
  let T := Q ^ ((h:ℝ) + 1 + ε)
  have tp : 0 < T := Real.rpow_pos_of_pos qp _
  have major : (N : ℝ) + K * T ≤ L * (N + T) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) hL)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) tp.le)
  have bound (M : ℤ) (z : ℤ → ℂ) :
      polySum f Q M N z ≤ 2 * C * L * (N + T) * energy M N z := by
    have he := main _ _ (u.cap_large hp hQ) (u.cutoff_large hQ) M N hn z
    rw [u.cap_identity hp qp ε] at he
    apply (u.sum_bound hp hQ M N z).trans
    apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
    calc
      2 * (C * ((N:ℝ) + K * T) * energy M N z) ≤
          2 * (C * (L * (N + T)) * energy M N z) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left major hc.le)
            (energy_nonneg _ _ _)) (by norm_num)
      _ = _ := by ring
  have all : ∀ v ∈ ratios f Q N, v ≤ 2 * C * L * (N + T) := by
    rintro _ ⟨M,z,hz,rfl⟩
    exact (div_le_iff₀ hz).mpr (bound M z)
  exact ⟨bound, ⟨_, fun v hv => all v hv⟩, csSup_le (ratios_nonempty f Q hn) all⟩

end
end RadicalSieve
