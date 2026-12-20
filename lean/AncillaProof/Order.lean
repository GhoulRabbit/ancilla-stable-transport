import AncillaProof.Bounds
noncomputable section
namespace Ancilla
def within (r : ℝ) : ℝ := 1-1/r^2
def across (s r : ℝ) : ℝ := (1-1/(s*r))/2
def ratio (s r : ℝ) : ℝ := 1 + (r-s)/(s*r^2-r)

theorem gap_identity {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    within r / 2 - across s r = b s r := by
  unfold within across b
  field_simp
  ring

theorem ratio_pos {s r : ℝ} (hs : 1 ≤ s) (hr : s < r) : 0 < s*r^2-r := by
  have hr1 : 1 < r := hs.trans_lt hr
  have hx : 0 < r := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg r), mul_pos hx (sub_pos.mpr hr1)]

theorem threshold_identity {s r : ℝ} (hs : 1 ≤ s) (hr : s < r) :
    within r = (2*ratio s r)*across s r := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := hs0.trans hr
  have hp := (ratio_pos hs hr).ne'
  unfold within ratio across
  field_simp
  ring

theorem required {s r K : ℝ} (hs : 1 ≤ s) (hr : s < r)
    (h : within r ≤ K * across s r) : ratio s r ≤ K/2 := by
  have hsr : 1 < s*r := by nlinarith
  have hpos : 0 < across s r := by
    have hk : 1/(s*r) < 1 := (div_lt_iff₀ (by linarith : 0 < s*r)).mpr (by linarith)
    unfold across
    linarith
  rw [threshold_identity hs hr] at h
  linarith [le_of_mul_le_mul_right h hpos]

theorem padding {s r K : ℝ} (hs : 1 ≤ s) (hr : s < r)
    (hK : 0 < K) (h : ratio s r ≤ K/2) : 0 ≤ across s r - within r/K := by
  have hsr : 1 < s*r := by nlinarith
  have hpos : 0 < across s r := by
    have hk : 1/(s*r) < 1 := (div_lt_iff₀ (by linarith : 0 < s*r)).mpr (by linarith)
    unfold across
    linarith
  rw [sub_nonneg, div_le_iff₀ hK, threshold_identity hs hr, mul_comm _ K]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

theorem even_value {s : ℝ} (hs : 1 ≤ s) :
    ratio s (2*s) = (4*s^2 - 1)/(4*s^2 - 2) := by
  have h1 := (ratio_pos hs (by linarith : s < 2*s)).ne'
  have h2 : 0 < 4*s^2 - 2 := by nlinarith
  unfold ratio
  field_simp
  ring

theorem ratio_loss {s r : ℝ} (hs : 1 ≤ s) (hr : s < r) :
    1 - ratio s r / ratio s (2*s) =
      (r-2*s)*(s*(r-2*s)+1)/((4*s^2-1)*(s*r^2-r)) := by
  rw [even_value hs]
  have h1 := (ratio_pos hs hr).ne'
  have h2 : 0 < 4*s^2-1 := by nlinarith
  have h3 : 0 < 4*s^2-2 := by nlinarith
  unfold ratio
  field_simp
  ring

theorem ratio_margin {s r : ℝ} (hs : 1 ≤ s) (hr : s < r)
    (h : r ≤ 2*s-1) :
    (s-1)/(s*(4*s^2-1)*r^2) ≤ 1 - ratio s r / ratio s (2*s) := by
  rw [ratio_loss hs hr]
  have h1 : 0 < 4*s^2-1 := by nlinarith
  have h2 : 0 < s := by linarith
  have h3 : 0 < r := by linarith
  have h₄ : s-1 ≤ (r-2*s)*(s*(r-2*s)+1) := by
    have ha : 1 ≤ 2*s-r := by linarith
    have hb : s-1 ≤ s*(2*s-r)-1 := by nlinarith
    have hc := mul_le_mul ha hb (by linarith : 0 ≤ s-1) (by linarith)
    linarith
  have h₅ : (4*s^2-1)*(s*r^2-r) ≤ s*(4*s^2-1)*r^2 := by
    linarith [mul_pos h1 h3]
  exact div_le_div₀ (by linarith) h₄ (mul_pos h1 (ratio_pos hs hr)) h₅

/-- The odd-block entropy loss fits in the ratio margin for s at least 4.
    The bound 69/100 is used for log 2. -/
theorem entropy_margin {s : ℝ} (hs : 4 ≤ s) :
    145 / (288 * (69/100) * (4*s^2-2)) < (s-1)/(s*(4*s^2-1)) := by
  have h1 : 0 < 4*s^2-1 := by nlinarith
  have h2 : 0 < 4*s^2-2 := by nlinarith
  have h3 : 0 < s := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (s-4), sub_nonneg.mpr hs,
    mul_nonneg (sq_nonneg (s-4)) (sub_nonneg.mpr hs)]

theorem rank_two_test :
    (15:ℕ)^10 < 2*14^10 ∧
    5^10 * 10000^11 < 16^10 * 3474^11 ∧
    5^10 * 10000^11 < 8^10 * 6523^11 ∧
    3474+6523 < 10000 := by decide

set_option exponentiation.threshold 512 in
theorem rank_three_test :
    (2:ℕ)^12 * 34^287 < 35^287 ∧
    596089^299 * 12^287 < 7^287 * 1000000^299 ∧
    403912^299 * 18^287 < 7^287 * 1000000^299 ∧
    1000000 < 596089+403912 := by decide

end Ancilla
end
