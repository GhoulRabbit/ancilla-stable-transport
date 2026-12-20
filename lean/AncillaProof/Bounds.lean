import AncillaProof.RankBound
open Finset
noncomputable section
namespace Ancilla

theorem b_nonneg {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) : 0 ≤ b s r :=
  div_nonneg (sub_nonneg.mpr hr) (by positivity)

theorem b_peak {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    1 / (8*s^2) - b s r = (r-2*s)^2 / (8*s^2*r^2) := by
  unfold b
  field_simp
  ring

theorem b_max {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    b s r ≤ 1/(8*s^2) ∧ (b s r = 1/(8*s^2) ↔ r = 2*s) := by
  constructor
  · rw [← sub_nonneg, b_peak hs hr]
    positivity
  · rw [eq_comm, ← sub_eq_zero, b_peak hs hr, div_eq_zero_iff, sq_eq_zero_iff,
      sub_eq_zero, or_iff_left (by positivity : (8:ℝ)*s^2*r^2 ≠ 0)]

theorem b_increasing {s r t : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hrt : r < t) (ht : t ≤ 2*s) : b s r < b s t := by
  have ht0 : 0 < t := by linarith
  have hn : 0 < s*(r+t)-r*t := by
    nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ r+t),
      mul_pos ht0 (sub_pos.mpr hrt)]
  unfold b
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hs (sub_pos.mpr hrt)) hn]

theorem b_decreasing {s r t : ℝ} (hs : 0 < s) (hr : 2*s ≤ r)
    (hrt : r < t) : b s t < b s r := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hn : 0 < r*t - s*(r+t) := by
    nlinarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ r+t),
      mul_pos hr0 (sub_pos.mpr hrt)]
  unfold b
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hs (sub_pos.mpr hrt)) hn]

/-- Midpoint concavity on the increasing part of the loss function. -/
theorem b_balance {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (hb : x+y ≤ 4*s) :
    b s x + b s y ≤ 2*b s ((x+y)/2) := by
  have he : 2*b s ((x+y)/2) - (b s x + b s y) =
      (x-y)^2 * (s*((x+y)^2 + 2*x*y) - x*y*(x+y)) /
        (2*s*x^2*y^2*(x+y)^2) := by
    unfold b
    field_simp
    ring
  have hp : 0 ≤ s*((x+y)^2 + 2*x*y) - x*y*(x+y) := by
    nlinarith only [mul_nonneg hs.le (sq_nonneg (x-y)),
      mul_nonneg hs.le (mul_pos hx hy).le,
      mul_nonneg (sub_nonneg.mpr hb) (mul_pos hx hy).le]
  rw [← sub_nonneg, he]
  positivity

theorem uniform_two {s r u : ℝ} (hs : 0 < s) (hr : 0 < r) (hu : 0 < u) :
    b s r + b s u ≤ 1/(4*s^2) ∧
      (b s r + b s u = 1/(4*s^2) → r=2*s ∧ u=2*s) := by
  obtain ⟨h1,e1⟩ := b_max hs hr
  obtain ⟨h2,e2⟩ := b_max hs hu
  have e : 1/(4*s^2) = 1/(8*s^2)+1/(8*s^2) := by field_simp; ring
  rw [e]
  exact ⟨add_le_add h1 h2, fun eq => ⟨e1.mp (by linarith), e2.mp (by linarith)⟩⟩

/-- Trimming to the positive and negative parts only reduces the size of
    a negative test result. -/
theorem scale_witness {E : Type*} [AddCommGroup E] [Module ℝ E] (B : Form E)
    (x : E) (a L : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hL : 0 ≤ L) (hx : -quad B x ≤ L) :
    -quad B (a • x) ≤ L := by
  rw [quad_smul, ← mul_neg]
  have h := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  exact h.trans (mul_le_of_le_one_left hL (by nlinarith))

/-- Combine a pointwise bound on contact gradients with the barycenter
    constraint, then compare an arbitrary state with the maximizer. -/
theorem face_bound {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (B : Form E) (x : E) (p : ι → ℝ) (z : ι → E) (L V : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hz : ∑ i, p i • z i = 0)
    (hV : V ≤ ∑ i, p i * quad B (z i))
    (hg : ∀ i, B (z i) (x + z i) ≤ L) : V ≤ L := by
  rw [← average_gradient B p z x hz] at hV
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hg i) (hp i))
  rw [← sum_mul, hm, one_mul] at h
  exact hV.trans h

end Ancilla
end
