import AncillaProof.Contact
noncomputable section
open Finset
namespace Ancilla
variable {ι : Type*} [Fintype ι]

def energy (m : ι → ι → ℝ) (d : ι → ℝ) :=
    ∑ i, ∑ j, m i j * d i * d j

def edge (m : ι → ι → ℝ) (d : ι → ℝ) (i j : ι) :=
    -m i j * (d i - d j)^2

theorem dirichlet (m : ι → ι → ℝ) (d : ι → ℝ)
    (hsym : ∀ i j, m i j = m j i) (hzero : ∀ i, ∑ j, m i j = 0) :
    ∑ i, ∑ j, edge m d i j = 2 * energy m d := by
  have ha : ∑ i, ∑ j, m i j * (d i)^2 = 0 := by
    simp only [← sum_mul, hzero, zero_mul, sum_const_zero]
  have hb : ∑ i, ∑ j, m i j * (d j)^2 = 0 := by
    rw [sum_comm]
    conv_lhs => enter [2, j, 2, i]; rw [hsym i j]
    exact ha
  have hx (i j : ι) : edge m d i j =
      2 * (m i j * d i * d j) - m i j * (d i)^2 - m i j * (d j)^2 := by
    unfold edge
    ring
  simp only [hx, sum_sub_distrib, ← mul_sum, ha, hb, sub_zero, energy]

variable [DecidableEq ι]

theorem restrict_cut (m : ι → ι → ℝ) (d : ι → ℝ)
    (hsym : ∀ i j, m i j = m j i) (hzero : ∀ i, ∑ j, m i j = 0)
    (hoff : ∀ i j, i ≠ j → m i j ≤ 0)
    (P Q : Finset ι) (hdis : Disjoint P Q)
    (hd : ∀ i ∈ P, ∀ j ∈ Q, d i - d j = 1) :
    (∑ i ∈ P, ∑ j ∈ Q, -m i j) ≤ energy m d := by
  have he (i j : ι) : 0 ≤ edge m d i j := by
    by_cases h : i = j
    · simp [edge, h]
    · exact mul_nonneg (neg_nonneg.mpr (hoff i j h)) (sq_nonneg _)
  have row (i : ι) (S : Finset ι) : ∑ j ∈ S, edge m d i j ≤ ∑ j, edge m d i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => he i j)
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ (P ∪ Q))
    (fun i _ _ => sum_nonneg (s := univ) (fun j _ => he i j))
  rw [sum_union hdis, dirichlet m d hsym hzero] at hsum
  have hbound := (add_le_add (sum_le_sum (s := P) (fun i _ => row i Q))
    (sum_le_sum (s := Q) (fun i _ => row i P))).trans hsum
  have hx : (∑ j ∈ Q, ∑ i ∈ P, edge m d j i) = (∑ i ∈ P, ∑ j ∈ Q, edge m d i j) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold edge
    rw [hsym j i]
    ring
  rw [hx] at hbound
  have hid : (∑ i ∈ P, ∑ j ∈ Q, edge m d i j) = ∑ i ∈ P, ∑ j ∈ Q, -m i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [edge, hd i hi j hj]
  rw [hid] at hbound
  linarith

/-- A support cut is tested with value zero on every spectator. -/
theorem cut (m : ι → ι → ℝ)
    (hsym : ∀ i j, m i j = m j i) (hzero : ∀ i, ∑ j, m i j = 0)
    (hoff : ∀ i j, i ≠ j → m i j ≤ 0)
    (hop : ∀ d, energy m d ≤ ∑ i, (d i)^2)
    (P Q : Finset ι) (hdis : Disjoint P Q)
    (s r : ℝ) (hr : 0 < r) (hp : (P.card : ℝ) = s) (hq : (Q.card : ℝ) = r-s) :
    (∑ i ∈ P, ∑ j ∈ Q, -m i j) ≤ s * (r-s) / r := by
  let d (i : ι) := if i ∈ P then (r-s)/r else if i ∈ Q then -s/r else 0
  have hx (i) (hi : i ∈ P) : d i = (r-s)/r := if_pos hi
  have hy (j) (hj : j ∈ Q) : d j = -s/r := by
    have hj' : j ∉ P := fun h => disjoint_left.mp hdis h hj
    simp [d, hj', hj]
  have hd (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : d i - d j = 1 := by
    rw [hx i hi, hy j hj]
    field_simp
  refine (restrict_cut m d hsym hzero hoff P Q hdis hd).trans ((hop d).trans ?_)
  have hu : (∑ i, (d i)^2) = ∑ i ∈ P ∪ Q, (d i)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hi' := not_or.mp (mt mem_union.mpr hi)
    simp [d, hi'.1, hi'.2]
  have hp' : (∑ i ∈ P, (d i)^2) = ∑ _i ∈ P, ((r-s)/r)^2 :=
    sum_congr rfl fun i hi => by rw [hx i hi]
  have hq' : (∑ i ∈ Q, (d i)^2) = ∑ _i ∈ Q, (-s/r)^2 :=
    sum_congr rfl fun i hi => by rw [hy i hi]
  rw [hu, sum_union hdis, hp', hq', sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, hp, hq]
  apply le_of_eq
  field_simp
  ring
end Ancilla
end
