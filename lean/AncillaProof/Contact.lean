import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace Ancilla

/-- Extract the first coefficient of a right-hand quadratic variation. -/
theorem firstCoeff {a b ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, 0 < t → t < ε → 0 ≤ t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra! neg
  let t := min (ε / 2) ((-a) / (2 * (|b| + 1)))
  have ht : 0 < t := lt_min (by positivity)
    (div_pos (neg_pos.mpr neg) (by positivity))
  have hsmall : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbound : t * (2 * (|b| + 1)) ≤ -a :=
    (le_div_iff₀ (by positivity : 0 < 2 * (|b| + 1))).mp (min_le_right _ _)
  have ht' : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
  have ha : a + t * b < 0 := by linarith
  have hn := mul_neg_of_pos_of_neg ht ha
  linarith [h t ht hsmall]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def quad (B : Form E) (x : E) := B x x

theorem quad_smul (B : Form E) (t : ℝ) (x : E) :
    quad B (t • x) = t ^ 2 * quad B x := by
  simp [quad, pow_two, mul_assoc]

/-- Translate the state at which the roof error is maximal to 0. The variable
    y is an atom of the translated feasible set. The domain can be a face. -/
theorem roof_contact (B : Form E) {D : Set E} (f : E → ℝ) (hc : ConvexOn ℝ D f)
    (hb : ∀ z ∈ D, f z ≤ f 0 + quad B z)
    {y : E} (hy : y ∈ D) (hmajor : f y ≤ quad B y)
    {ε : ℝ} (hε : 0 < ε) (hray : ∀ t : ℝ, 0 < t → t < ε → (-t) • y ∈ D) :
    f 0 ≤ quad B y := by
  apply sub_nonneg.mp
  apply firstCoeff (a := quad B y - f 0) (b := quad B y) hε
  intro t ht hs
  have hp : 0 < 1 + t := by positivity
  have hz := hray t ht hs
  have hz' := hb _ hz
  rw [quad_smul, neg_sq] at hz'
  have hc' := hc.2 hy hz (show 0 ≤ t / (1+t) by positivity)
    (show 0 ≤ 1 / (1+t) by positivity)
    (by rw [← add_div, add_comm t 1, div_self hp.ne'])
  rw [smul_smul, ← add_smul, show t/(1+t)+1/(1+t)*(-t) = 0 by
    field_simp, zero_smul, smul_eq_mul, smul_eq_mul] at hc'
  have hmul := mul_le_mul_of_nonneg_left hmajor ht.le
  field_simp at hc'
  rw [neg_smul] at hz'
  have hw := (le_div_iff₀ hp).mp hc'
  linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Equality in the convex average holds pointwise for positive weights. -/
theorem contact_all (p f : ι → ℝ) (hp : ∀ i, 0 < p i) (hm : ∑ i, p i = 1)
    (m : ℝ) (hb : ∀ i, m ≤ f i) (he : ∑ i, p i * f i = m) : ∀ i, f i = m := by
  have hz : ∑ i, p i * (f i - m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, he, ← sum_mul, hm, one_mul, sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hp i).le (sub_nonneg.mpr (hb i)))).mp hz
  exact fun i => sub_eq_zero.mp ((mul_eq_zero.mp (h0 i (mem_univ _))).resolve_left (hp i).ne')

/-- A centered random displacement contributes just its quadratic dispersion. -/
theorem centered_sum (B : Form E) (x : E) (p : ι → ℝ) (z : ι → E)
    (hm : ∑ i, p i = 1) (hz : ∑ i, p i • z i = 0) :
    ∑ i, p i * quad B (x + z i) = quad B x + ∑ i, p i * quad B (z i) := by
  have h1 := congrArg (B x) hz
  have h2 := congrArg (fun u => B u x) hz
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h1
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at h2
  simp only [quad, map_add, LinearMap.add_apply, mul_add, sum_add_distrib,
    h1, h2, ← sum_mul, hm, one_mul, add_zero, zero_add]

/-- Two independent rank reductions. No sign is assumed for the dispersions. -/
theorem two_roundings (B : Form E) (x : E) (p : ι → ℝ) (z : ι → E)
    (q : κ → ℝ) (v : κ → E) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hm : ∑ i, p i = 1) (hn : ∑ j, q j = 1)
    (hz : ∑ i, p i • z i = 0) (hv : ∑ j, q j • v j = 0)
    (htest : ∀ i j, 0 ≤ quad B (x + z i + v j)) :
    -quad B x ≤ (∑ i, p i * quad B (z i)) + ∑ j, q j * quad B (v j) := by
  have a (i : ι) : 0 ≤ quad B (x + z i) + ∑ j, q j * quad B (v j) := by
    rw [← centered_sum B (x + z i) q v hn hv]
    exact sum_nonneg (fun j _ => mul_nonneg (hq j) (htest i j))
  have h := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hp i) (a i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul,
    centered_sum B x p z hm hz] at h
  linarith

/-- For the translated ensemble, the average of the linear variation at the
    unshifted atom agrees with the roof value. -/
theorem average_gradient (B : Form E) (p : ι → ℝ) (z : ι → E) (x : E)
    (hz : ∑ i, p i • z i = 0) :
    ∑ i, p i * B (z i) (x + z i) = ∑ i, p i * quad B (z i) := by
  have h := congrArg (fun u => B u x) hz
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at h
  simp only [quad, map_add, mul_add, sum_add_distrib, h, zero_add]

end Ancilla
end
