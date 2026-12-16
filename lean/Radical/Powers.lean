import Radical.Main

namespace RadicalSieve
noncomputable section
open scoped Classical

def bases (Q : ℝ) := Finset.Icc 1 ⌊Q⌋₊

lemma mem_bases {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} :
    q ∈ bases Q ↔ 1 ≤ q ∧ (q : ℝ) ≤ Q := by
  simp only [bases, Finset.mem_Icc, Nat.le_floor_iff hQ]

lemma two_le_pow {Q : ℝ} (hQ : 2 ≤ Q) {h : ℕ} (hh : 1 ≤ h) : 2 ≤ Q^h :=
  hQ.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ Q) hh)

lemma power_exponent {Q : ℝ} (hQ : 0 < Q) {h : ℕ} (hh : 1 ≤ h) (ε : ℝ) :
    (Q^h) ^ (1 + ε/h) * Q = Q ^ ((h:ℝ) + 1 + ε) := by
  have hh' : (h : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast_mul hQ.le,
    show (h:ℝ) + 1 + ε = (h:ℝ) * (1 + ε/h) + 1 by field_simp; ring,
    Real.rpow_add hQ, Real.rpow_one]

lemma reduced_power (q : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    reduced (q^h) = (Finset.Icc 1 (q^h)).filter (fun a => a.Coprime q) := by
  unfold reduced
  apply Finset.filter_congr
  intro a _
  exact ⟨fun hcop => hcop.of_dvd_right (dvd_pow_self q (by omega : h ≠ 0)),
    fun hc => hc.pow_right h⟩

/-- Corollary 2. The numerator filter is the coprimality condition with the base q. -/
theorem zhao_power_moduli_large_sieve (hV : TruncatedVojtaMovingTargets)
    (h : ℕ) (hh : 1 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 2 ≤ Q →
      ∀ (M : ℤ) (N : ℕ) (_ : 0 < N) (z : ℤ → ℂ),
      (∑ q ∈ bases Q, ∑ a ∈ (Finset.Icc 1 (q^h)).filter (fun a => a.Coprime q),
        ‖signal M N z ((a : ℝ) / (q^h : ℕ))‖ ^ 2) ≤
          C * (N + Q ^ ((h:ℝ) + 1 + ε)) * energy M N z := by
  have h0 : h ≠ 0 := by omega
  obtain ⟨C,hc,main⟩ := radical_large_sieve hV (ε/h) (by positivity)
  refine ⟨C, hc, ?_⟩
  intro Q hQ M N hn z
  have hq : 0 < Q := by linarith
  have hp := two_le_pow hQ hh
  have sub : (bases Q).image (fun q => q^h) ⊆ denominators (Q^h) Q := by
    intro b hb
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨h₁,h₂⟩ := (mem_bases hq.le).mp hq'
    apply (mem_denominators (by positivity)).mpr
    refine ⟨⟨Nat.one_le_pow _ _ h₁, ?_⟩, ?_⟩
    · rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ _
    · rw [rad_pow _ h0]
      exact (Nat.cast_le.mpr (rad_le _)).trans h₂
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := modulusSum M N z) sub
    (fun b _ _ => modulus_nonneg M N z b)
  rw [Finset.sum_image (Nat.pow_left_injective h0).injOn] at le
  have bound := le.trans (main _ _ hp (by linarith) M N hn z)
  rw [power_exponent hq hh] at bound
  simp only [modulusSum, reduced_power _ hh] at bound
  exact bound

lemma full_rad_bound {B : ℝ} {h b : ℕ} (hh : 1 ≤ h) (hb : 1 ≤ b)
    (hub : (b : ℝ) ≤ B) (hf : Full h b) : (rad b : ℝ) ≤ B ^ (1 / (h:ℝ)) := by
  have hn : (h : ℝ) ≠ 0 := by positivity
  have hb0 : b ≠ 0 := by omega
  have hpow : (rad b : ℝ) ^ h ≤ B := by
    rw [← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hb (hf.rad_pow_dvd hb0))).trans hub
  rw [one_div]
  have hu := Real.rpow_le_rpow (by positivity) hpow (inv_nonneg.mpr (Nat.cast_nonneg h))
  rw [← Real.rpow_natCast, Real.rpow_rpow_inv (by positivity) hn] at hu
  exact hu

/-- Corollary 3. One constant works for all h at the given precision. -/
theorem h_full_large_sieve (hV : TruncatedVojtaMovingTargets) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → ∀ B : ℝ, 2 ≤ B →
      ∀ (M : ℤ) (N : ℕ) (_ : 0 < N) (z : ℤ → ℂ),
      (∑ b ∈ (bases B).filter (Full h), modulusSum M N z b) ≤
        C * (N + B ^ (1 + 1 / (h:ℝ) + ε)) * energy M N z := by
  classical
  obtain ⟨C,hc,main⟩ := radical_large_sieve hV ε hε
  refine ⟨C,hc,?_⟩
  intro h hh B hb M N hn z
  have hb0 : 0 < B := by linarith
  have sub : (bases B).filter (Full h) ⊆ denominators B (B ^ (1 / (h:ℝ))) := by
    intro b hmem
    obtain ⟨hx, hf⟩ := Finset.mem_filter.mp hmem
    obtain ⟨h₁,h₂⟩ := (mem_bases hb0.le).mp hx
    exact (mem_denominators hb0.le).mpr ⟨⟨h₁,h₂⟩, full_rad_bound hh h₁ h₂ hf⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := modulusSum M N z) sub
    (fun b _ _ => modulus_nonneg M N z b)
  have hr : 1 ≤ B ^ (1 / (h:ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
  have bound := le.trans (main _ _ hb hr M N hn z)
  rw [← Real.rpow_add hb0, show 1 + ε + 1 / (h:ℝ) = 1 + 1 / (h:ℝ) + ε by ring] at bound
  exact bound

end
end RadicalSieve
