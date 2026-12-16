import Radical.Polynomial
import Radical.Domain

/-! Independent statement checks. In particular, the exceptional polynomial is
chosen before the integer coordinates, and all positive moduli retain multiplicity. -/
namespace RadicalSieve
noncomputable section
open scoped Real Classical
open Polynomial

theorem affine_interface_exact :
    TruncatedVojtaMovingTargets ↔
      ∀ m : ℕ, 4 ≤ m →
      ∃ (C : ℝ) (F : MvPolynomial (Fin (m+1)) ℚ), F ≠ 0 ∧
      ∀ (x y : ℤ) (s t : Fin m → ℤ), Int.gcd x y = 1 → x ≠ 0 → y ≠ 0 →
        (∀ j, Int.gcd (s j) (t j) = 1 ∧ t j ≠ 0 ∧ x * t j - y * s j ≠ 0) →
        MvPolynomial.eval (Fin.cons ((x : ℚ) / y) (fun j => (s j : ℚ) / t j)) F ≠ 0 →
        ((m : ℝ) - 1 / (m : ℝ)) * Real.log (max |(x:ℝ)| |(y:ℝ)|) ≤
          Real.log (rad (Int.natAbs (x*y*∏ j, (x*t j - y*s j))) : ℝ) +
          (1 + 1 / (m : ℝ)) * (∑ j, Real.log (max |(s j:ℝ)| |(t j:ℝ)|)) + C :=
  Iff.rfl

theorem index_shift {A : Type} [AddCommMonoid A] (M : ℤ) (N : ℕ) (f : ℤ → A) :
    (∑ j ∈ Finset.range N, f (M + (j+1 : ℕ))) =
      ∑ n ∈ Finset.Icc (M+1) (M+N), f n := by
  apply Finset.sum_bij (fun j _ => M + (j+1 : ℕ))
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ e
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨(n-M-1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem signal_interval (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (w : ℝ) :
    signal M N z w = ∑ n ∈ Finset.Icc (M+1) (M+N),
      z n * Complex.exp (2 * π * Complex.I * ((n : ℝ) * w : ℝ)) :=
  index_shift M N (fun n => z n * Complex.exp (2 * π * Complex.I * ((n : ℝ) * w : ℝ)))

theorem energy_interval (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :
    energy M N z = ∑ n ∈ Finset.Icc (M+1) (M+N), ‖z n‖ ^ 2 :=
  index_shift M N (fun n => ‖z n‖ ^ 2)

theorem modulus_exact (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (b : ℕ) :
    modulusSum M N z b =
      ∑ a ∈ (Finset.Icc 1 b).filter (fun a => a.Coprime b),
      ‖∑ n ∈ Finset.Icc (M+1) (M+N),
        z n * phase ((n:ℝ) * ((a:ℝ)/b))‖ ^ 2 := by
  unfold modulusSum reduced
  simp_rw [signal_interval]
  rfl

theorem polynomial_exact (f : Polynomial ℤ) (Q : ℝ) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :
    polySum f Q M N z =
      ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => 1 ≤ f.eval (q : ℤ)),
        modulusSum M N z (f.eval (q : ℤ)).toNat := rfl

theorem full_exact (b h : ℕ) :
    Full h b ↔ ∀ p : ℕ, p.Prime → p ∣ b → p ^ h ∣ b := Iff.rfl

end
end RadicalSieve
