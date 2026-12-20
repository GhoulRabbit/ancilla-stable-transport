import AncillaProof.Bounds
open Finset
noncomputable section
namespace Ancilla
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- A trace-preserving subset design with fixed positive height c has the
    claimed expectation coordinate by coordinate. -/
theorem subset_mean (p : κ → ℝ) (v : κ → ι → ℝ) (c : ℝ) (x : ι → ℝ)
    (hc : 0 < c) (hv : ∀ i, ∑ j, p j * v j i = x i/c) :
    ∀ i, ∑ j, p j * (c * v j i) = x i := by
  intro i
  simp only [mul_left_comm (p _) c, ← mul_sum, hv]
  field_simp

theorem fixed_height (v : ι → ℝ) (c m : ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1)
    (hm : ∑ i, v i = m) :
    (∑ i, c * v i) = c*m ∧ (∑ i, (c*v i)^2) = c^2*m := by
  constructor
  · rw [← mul_sum, hm]
  · simp only [mul_pow, show ∀ i, (v i)^2 = v i from
      fun i => by rcases hv i with h|h <;> simp [h], ← mul_sum, hm]

/-- Exact scalar remainder when a tail of n entries is filled with m
    slots. z is the total mass in the tail. -/
theorem tail_gain {n m z u : ℝ} (hm : 0 < m) (hn : m < n)
    (hz : z^2 ≤ n*u) :
    z^2/m - u ≤ (z/m)^2*m*(n-m)/n := by
  have hn' := hm.trans hn
  have he : (z/m)^2*m*(n-m)/n = z^2/m - z^2/n := by field_simp; ring
  rw [he]
  exact sub_le_sub_left ((div_le_iff₀ hn').mpr (by linarith)) _

theorem tail_cauchy (x : ι → ℝ) : (∑ i, x i)^2 ≤
    (Fintype.card ι : ℝ) * ∑ i, (x i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) x

/-- k large coordinates are unchanged. On a probability vector the common
    height is at most 1/s. -/
theorem flattening {s r k c u : ℝ} (hs : 0 < s)
    (hks : k < s) (hr : s < r) (hc : 0 ≤ c) (hh : c*s ≤ 1)
    (hcs : ((s-k)*c)^2 ≤ (r-k)*u) :
    (s-k)*c^2-u ≤ (1/s-1/r)*(1 - k*(r-s)/(s*(r-k))) := by
  have hm : 0 < s-k := by linarith
  have hn : 0 < r-k := by linarith
  have hr' := hs.trans hr
  have hg := tail_gain hm (by linarith : s-k < r-k) hcs
  have h1 : c ≤ 1/s := (le_div_iff₀ hs).mpr hh
  have h2 : c^2 ≤ (1/s)^2 := pow_le_pow_left₀ hc h1 2
  have he : ((s-k)*c)^2/(s-k) = (s-k)*c^2 := by field_simp; ring
  rw [he, mul_div_cancel_left₀ _ hm.ne'] at hg
  have heq : (1/s-1/r)*(1 - k*(r-s)/(s*(r-k))) =
      (1/s)^2*(s-k)*(r-k-(s-k))/(r-k) := by field_simp; ring
  rw [heq]
  refine hg.trans ?_
  have h3 : 0 < r-k-(s-k) := by linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 hm.le) h3.le) hn.le

/-- Sharp pointwise lower bound once the two matrix ensembles and their
    expected purity gains have been supplied. -/
theorem pointwise {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B N : Form E) (x : E) (p : ι → ℝ) (z : ι → E)
    (q : κ → ℝ) (v : κ → E) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hm : ∑ i, p i = 1) (hn : ∑ j, q j = 1)
    (hz : ∑ i, p i • z i = 0) (hv : ∑ j, q j • v j = 0)
    (htest : ∀ i j, 0 ≤ quad B (x + z i + v j)) (hc : ∀ y, quad B y ≤ quad N y)
    (a b : ℝ) (h1 : ∑ i, p i * quad N (z i) = a) (h2 : ∑ j, q j * quad N (v j) = b) :
    -(a+b) ≤ quad B x := by
  have h := two_roundings B x p z q v hp hq hm hn hz hv htest
  have ha := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hc (z i)) (hp i))
  have hb := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hc (v j)) (hq j))
  linarith

/-- Block-square completion for the trace terms. -/
theorem remaining_squares (a T z : ι → ℝ) (ha : ∀ i, 0 < a i) (η : ℝ)
    (hη : 0 < η) (hz : ∑ i, a i*(z i)^2 = η) :
    0 ≤ (∑ i, (T i)^2/a i) - (∑ i, z i * T i)^2/η := by
  let c := (∑ i, z i * T i)/η
  have h (i : ι) : 0 ≤ (T i)^2/a i - (2*c)*(z i*T i) + c^2*(a i*(z i)^2) := by
    have hi := ha i
    have e : (T i)^2/a i - (2*c)*(z i*T i) + c^2*(a i*(z i)^2) =
        (T i-c*a i*z i)^2/a i := by field_simp; ring
    rw [e]
    positivity
  have he := sum_nonneg (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ (2*c), ← mul_sum _ _ (c^2), hz] at he
  convert he using 1
  unfold c
  field_simp
  ring

end Ancilla
end
