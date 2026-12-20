import AncillaProof.Contact
open Finset
noncomputable section
namespace Ancilla
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem expansion (B : Form E) (x v : E) (t : ℝ) :
    quad B (x + t • v) = quad B x +
    t * (B x v + B v x) + t^2 * quad B v := by
  simp only [quad, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

theorem signs_pair (B : Form E) (x v : E) (t : ℝ) :
    quad B (x + t • v) + quad B (x + (-t) • v)
      = 2 * quad B x + 2 * t ^ 2 * quad B v := by
  rw [expansion, expansion]
  ring

theorem one_sided (B : Form E) (x v : E)
    (h : ∀ t : ℝ, 0 < t → t < 1 → quad B x ≤ quad B (x + t • v)) :
    0 ≤ B x v + B v x := by
  apply firstCoeff (b := quad B v) zero_lt_one
  intro t ht lt
  have hb := h t ht lt
  rw [expansion] at hb
  linarith

theorem stationary (B : Form E) (x v : E)
    (h : ∀ t : ℝ, |t| < 1 → quad B x ≤ quad B (x + t • v)) :
    B x v + B v x = 0 := by
  have ha := one_sided B x v (fun t ht lt => h t (by rwa [abs_of_pos ht]))
  have hb := one_sided B x (-v) (by
    intro t ht lt
    have h' := h (-t) (by rwa [abs_neg, abs_of_pos ht])
    rwa [neg_smul, ← smul_neg] at h')
  simp only [map_neg, LinearMap.neg_apply] at hb
  linarith

/-- Rotating a single occupied eigenvector. For t equal to the squared
    sine, the four equally weighted phases give the two signed directions
    u and v. The cross coefficient need not have either sign. -/
theorem rotation (B : Form E) (x d u v : E) (a g h w : ℝ)
    (ha : 0 < a)
    (hdiag : B x d + B d x = 2 * (h - g))
    (hphase : quad B u + quad B v = 2 * w)
    (hmin : ∀ t : ℝ, 0 < t → t < 1 → ∀ z, z = u ∨ z = v →
      ∀ c : ℝ, c^2 = a^2 * (t*(1-t)) →
        quad B x ≤ quad B (x + (a*t) • d + c • z)) :
    (2 * (g - h)) * (1/a) ≤ w := by
  have h0 : 0 ≤ 2 * a * (h - g) + a^2 * w := by
    apply firstCoeff (b := a^2 * (quad B d - w)) zero_lt_one
    intro t ht lt
    let c := Real.sqrt (a^2 * (t*(1-t)))
    have hc : c^2 = a^2 * (t*(1-t)) :=
      Real.sq_sqrt (mul_nonneg (sq_nonneg a) (mul_nonneg ht.le (by linarith)))
    have pair (z : E) (hz : z = u ∨ z = v) :
        2 * quad B x ≤ 2 * quad B (x + (a*t) • d) + 2 * c^2 * quad B z := by
      rw [← signs_pair]
      have hn := hmin t ht lt z hz
      rw [two_mul]
      exact add_le_add (hn c hc) (hn (-c) (by rw [neg_sq, hc]))
    have hw := add_le_add (pair u (.inl rfl)) (pair v (.inr rfl))
    rw [expansion, hdiag, hc, show quad B v = 2*w - quad B u by linarith] at hw
    linarith only [hw]
  rw [← mul_div_assoc, mul_one, div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ ha
  linarith

end Ancilla
end
