import AncillaProof.Rotation
import AncillaProof.Cut
open Finset
noncomputable section
namespace Ancilla

/-- Active branch of b_s. -/
def b (s r : ℝ) : ℝ := (r-s)/(2*s*r^2)

variable {ι : Type*}

theorem reciprocal_gap (P : Finset ι) (a : ι → ℝ) (s : ℝ)
    (hp : (P.card : ℝ) = s) (ha : ∀ i ∈ P, 0 < a i) (hm : ∑ i ∈ P, a i = 1) :
    (∑ i ∈ P, (1-s*a i)^2 / a i) = (∑ i ∈ P, 1/a i) - s^2 := by
  have h : (∑ i ∈ P, (1-s*a i)^2 / a i) =
      ∑ i ∈ P, (1/a i - 2*s + s^2*a i) := by
    apply sum_congr rfl
    intro i hi
    have hn := (ha i hi).ne'
    field_simp
    ring
  rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum P a (s^2), hm, sum_const,
    nsmul_eq_mul, hp]
  ring

theorem reciprocal (P : Finset ι) (a : ι → ℝ) (s : ℝ)
    (hp : (P.card : ℝ) = s) (ha : ∀ i ∈ P, 0 < a i) (hm : ∑ i ∈ P, a i = 1) :
    s^2 ≤ ∑ i ∈ P, 1/a i := by
  rw [← sub_nonneg, ← reciprocal_gap P a s hp ha hm]
  exact sum_nonneg (fun i hi => div_nonneg (sq_nonneg _) (ha i hi).le)

theorem reciprocal_rigid (P : Finset ι) (a : ι → ℝ) (s : ℝ)
    (hp : (P.card : ℝ) = s) (ha : ∀ i ∈ P, 0 < a i) (hm : ∑ i ∈ P, a i = 1)
    (he : ∑ i ∈ P, 1/a i ≤ s^2) : ∀ i ∈ P, a i = 1/s := by
  have he' := he.antisymm (reciprocal P a s hp ha hm)
  have hz := reciprocal_gap P a s hp ha hm
  rw [he', sub_self] at hz
  have e := (sum_eq_zero_iff_of_nonneg
    (fun i hi => div_nonneg (sq_nonneg (1-s*a i)) (ha i hi).le)).mp hz
  intro i hi
  have h1 := (div_eq_zero_iff.mp (e i hi)).resolve_right (ha i hi).ne'
  have h2 : 1 = s*a i := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have ns : s ≠ 0 := by intro h; simp [h] at h2
  exact (eq_div_iff ns).mpr (by linarith)

/-- Tracelessness on the face gives the factor r, including all occupied
    directions. This sum uses no sign assumption on the h_j. -/
theorem sum_phase (P Q : Finset ι) (a h : ι → ℝ) (m : ι → ι → ℝ)
    (s r g : ℝ) (hq : (Q.card : ℝ) = r-s)
    (hh : ∑ j ∈ Q, h j = -s*g)
    (hrot : ∀ i ∈ P, ∀ j ∈ Q, 2*(g-h j)*(1/a i) ≤ -m i j) :
    2*r*g*(∑ i ∈ P, 1/a i) ≤ ∑ i ∈ P, ∑ j ∈ Q, -m i j := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hle := sum_le_sum (s := Q) (fun j hj => hrot i hi j hj)
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, hh, sum_const, nsmul_eq_mul, hq] at hle
  convert hle using 1
  ring

theorem aggregate (s r g u : ℝ) (hs : 0 < s) (hr : s < r) (hu : s^2 ≤ u)
    (hk : 2*r*g*u ≤ s*(r-s)/r) :
    g ≤ b s r ∧ (g = b s r → u ≤ s^2) := by
  have hr0 : 0 < r := by linarith
  have nb : 0 < b s r := div_pos (by linarith) (by positivity)
  have hc : 2*r*(b s r)*s^2 = s*(r-s)/r := by
    unfold b
    field_simp
    ring
  rw [← hc] at hk
  constructor
  · by_cases hg : 0 < g
    · have h := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*r*g)).trans hk
      have hi := le_of_mul_le_mul_right h (by positivity : (0:ℝ) < s^2)
      exact le_of_mul_le_mul_left hi (by positivity : 0 < 2*r)
    · linarith
  · intro he
    subst g
    exact le_of_mul_le_mul_left hk (by positivity)

variable [Fintype ι] [DecidableEq ι]

/-- The contact-atom estimate, with the exact equality condition on its
    nonzero eigenvalues. The diagonal compression m may include spectators. -/
theorem atom (m : ι → ι → ℝ) (P Q : Finset ι) (a h : ι → ℝ)
    (s r g : ℝ) (hs : 0 < s) (hr : s < r)
    (hdis : Disjoint P Q) (hp : (P.card : ℝ) = s) (hq : (Q.card : ℝ) = r-s)
    (hsym : ∀ i j, m i j = m j i) (hzero : ∀ i, ∑ j, m i j = 0)
    (hoff : ∀ i j, i ≠ j → m i j ≤ 0)
    (hop : ∀ d, energy m d ≤ ∑ i, (d i)^2)
    (ha : ∀ i ∈ P, 0 < a i) (hm : ∑ i ∈ P, a i = 1)
    (hh : ∑ j ∈ Q, h j = -s*g)
    (hrot : ∀ i ∈ P, ∀ j ∈ Q, 2*(g-h j)*(1/a i) ≤ -m i j) :
    g ≤ b s r ∧ (g = b s r → ∀ i ∈ P, a i = 1/s) := by
  have hk := (sum_phase P Q a h m s r g hq hh hrot).trans
    (cut m hsym hzero hoff hop P Q hdis s r (by linarith) hp hq)
  have hb := aggregate s r g _ hs hr (reciprocal P a s hp ha hm) hk
  exact ⟨hb.1, fun he => reciprocal_rigid P a s hp ha hm (hb.2 he)⟩

end Ancilla
end
