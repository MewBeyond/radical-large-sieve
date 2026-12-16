import Radical.Base

/-! Integral normal form. Coprimality of the two values at zero and one
is a direct content argument for the primitive linear power. -/
namespace RadicalSieve
open Polynomial
noncomputable section

/-- The positive-leading-coefficient part of the exceptional polynomial class. -/
def Exceptional (h : ℕ) (f : Polynomial ℤ) : Prop :=
  ∃ c ξ : ℚ, 0 < c ∧ f.map (Int.castRingHom ℚ) = C c * (X - C ξ)^h

lemma Exceptional.degree {h : ℕ} {f : Polynomial ℤ} (hf : Exceptional h f) :
    f.natDegree = h := by
  obtain ⟨c, ξ, hc, eq⟩ := hf
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f, eq,
    natDegree_C_mul hc.ne', natDegree_pow, natDegree_X_sub_C, mul_one]

lemma two_values_coprime (h : ℕ) {p r : ℤ} (hpr : p.gcd r = 1) :
    ((-p)^h).gcd ((r-p)^h) = 1 := by
  have he : (-p).gcd (r-p) = 1 := by
    rw [Int.neg_gcd, Int.gcd_eq_one_iff]
    intro a hp hdr
    exact Int.gcd_eq_one_iff.mp hpr a hp ((dvd_sub_left hp).mp hdr)
  rw [Int.gcd_def] at he
  rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_pow]
  exact Nat.Coprime.pow h h he

lemma integral_multiplier {u v a b : ℤ} (huv : u.gcd v = 1)
    {k : ℚ} (hk : 0 < k) (ha : (a : ℚ) = k * u) (hb : (b : ℚ) = k * v) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℚ) = k := by
  have hbez := Int.gcd_eq_gcd_ab u v
  rw [huv, Nat.cast_one] at hbez
  let t := a * u.gcdA v + b * u.gcdB v
  have ht : (t : ℚ) = k := by
    have e : (1:ℚ) = (u:ℚ) * u.gcdA v + (v:ℚ) * u.gcdB v := by exact_mod_cast hbez
    unfold t
    push_cast
    rw [ha, hb]
    linear_combination -k * e
  have ht0 : 0 < t := by exact_mod_cast (show (0:ℚ) < t from ht.symm ▸ hk)
  refine ⟨t.toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0.le, ht]

lemma rational_representation {h : ℕ} {f : Polynomial ℤ} {c ξ : ℚ}
    (he : f.map (Int.castRingHom ℚ) = C c * (X - C ξ)^h) (q : ℤ) :
    ((f.eval q : ℤ) : ℚ) = c / (ξ.den : ℚ)^h * (((ξ.den : ℤ) * q - ξ.num : ℤ)^h : ℤ) := by
  have val := congrArg (Polynomial.eval ((Int.castRingHom ℚ) q)) he
  rw [eval_map, eval₂_at_apply, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_C] at val
  change ((f.eval q : ℤ) : ℚ) = c * ((q:ℚ)-ξ)^h at val
  have nz : (ξ.den : ℚ) ≠ 0 := by exact_mod_cast ξ.den_nz
  have rat : (q:ℚ)-ξ = ((ξ.den:ℚ)*q - ξ.num)/ξ.den := by
    rw [sub_div, mul_div_cancel_left₀ _ nz, Rat.num_div_den]
  rw [val, rat, div_pow]
  push_cast
  ring

/-- The scalar c / den(ξ)^h is a positive integer, with no hypothesis
on the integrality of ξ. -/
theorem integral_normalization {h : ℕ} {f : Polynomial ℤ} {c ξ : ℚ}
    (hc : 0 < c) (he : f.map (Int.castRingHom ℚ) = C c * (X - C ξ)^h) :
    ∃ d : ℕ, 1 ≤ d ∧ (d : ℚ) = c / (ξ.den : ℚ)^h ∧
      f = C (d:ℤ) * (C (ξ.den:ℤ) * X - C ξ.num)^h := by
  have prim : ξ.num.gcd (ξ.den:ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact ξ.reduced
  have pos : 0 < c / (ξ.den : ℚ)^h := by have := ξ.den_pos; positivity
  have h0 := rational_representation he 0
  have h1 := rational_representation he 1
  rw [mul_zero, zero_sub] at h0
  rw [mul_one] at h1
  obtain ⟨d, hd, heq⟩ := integral_multiplier (two_values_coprime h prim) pos h0 h1
  refine ⟨d, hd, heq, Polynomial.funext fun q => ?_⟩
  rw [eval_mul, eval_C, eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_C]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_natCast, heq, rational_representation he]

structure Normalized (h : ℕ) (f : Polynomial ℤ) where
  d : ℕ
  r : ℕ
  p : ℤ
  dpos : 1 ≤ d
  rpos : 1 ≤ r
  reduced : Int.gcd p r = 1
  value : ∀ q : ℤ, f.eval q = (d : ℤ) * ((r:ℤ) * q - p)^h

lemma Exceptional.normalize {h : ℕ} {f : Polynomial ℤ} (hf : Exceptional h f) :
    Nonempty (Normalized h f) := by
  obtain ⟨c, ξ, hc, he⟩ := hf
  obtain ⟨d, hd, _, hf⟩ := integral_normalization hc he
  refine ⟨⟨d, ξ.den, ξ.num, hd, ξ.den_pos, ?_, ?_⟩⟩
  · rw [Int.gcd_def, Int.natAbs_natCast]
    exact ξ.reduced
  · intro q
    rw [hf, eval_mul, eval_C, eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_C]

end
end RadicalSieve
