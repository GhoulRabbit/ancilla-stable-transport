import AncillaProof.Order
import AncillaProof.Spectral
open Finset
noncomputable section
namespace Ancilla

variable {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]
variable [Fintype ι] [DecidableEq ι]

/-- Data in a basis adapted to one contact point. x is the centered atom.
    D is the translated face, A the translated set of rank-limited states.
    u, v are the two phase directions. The atom is not assumed minimal. -/
structure Chart (ι : Type*) [Fintype ι] [DecidableEq ι]
    (B : Form E) (A : Set E) (x : E) (s r g : ℝ) where
  m : ι → ι → ℝ
  P : Finset ι
  Q : Finset ι
  a : ι → ℝ
  h : ι → ℝ
  d : ι → ι → E
  u : ι → ι → E
  v : ι → ι → E
  dis : Disjoint P Q
  psize : (P.card : ℝ) = s
  qsize : (Q.card : ℝ) = r-s
  sym : ∀ i j, m i j = m j i
  zero : ∀ i, ∑ j, m i j = 0
  contract : ∀ z, energy m z ≤ ∑ i, (z i)^2
  phase : ∀ i j, i ≠ j → quad B (u i j) + quad B (v i j) = 2 * (-m i j)
  phpos : ∀ i j, i ≠ j → 0 ≤ quad B (u i j) ∧ 0 ≤ quad B (v i j)
  apos : ∀ i ∈ P, 0 < a i
  mass : ∑ i ∈ P, a i = 1
  tr : ∑ j ∈ Q, h j = -s*g
  diag : ∀ i ∈ P, ∀ j ∈ Q, B x (d i j) + B (d i j) x = 2 * (h j - g)
  feasible : ∀ i ∈ P, ∀ j ∈ Q, ∀ t : ℝ, 0 < t → t < 1 →
    ∀ z, z = u i j ∨ z = v i j → ∀ c : ℝ, c^2 = (a i)^2 * (t*(1-t)) →
      x + (a i*t) • d i j + c • z ∈ A

theorem chart_bound {B : Form E} {A : Set E} {x : E} {s r g : ℝ} (hs : 0 < s) (hr : s < r)
    (M : Chart ι B A x s r g) (hmin : ∀ z ∈ A, quad B x ≤ quad B z) :
    g ≤ b s r ∧ (g = b s r → ∀ i ∈ M.P, M.a i = 1/s) := by
  refine atom M.m M.P M.Q M.a M.h s r g hs hr M.dis M.psize M.qsize M.sym M.zero ?_
    M.contract M.apos M.mass M.tr ?_
  · intro i j h
    obtain ⟨hu,hv⟩ := M.phpos i j h
    linarith [M.phase i j h]
  · intro i hi j hj
    have hn : i ≠ j := by
      intro he
      exact disjoint_left.mp M.dis hi (he.symm ▸ hj)
    apply rotation B x (M.d i j) (M.u i j) (M.v i j) _ _ _ _ (M.apos i hi)
      (M.diag i hi j hj) (M.phase i j hn)
    intro t ht h1 z hz c hc
    exact hmin _ (M.feasible i hi j hj t ht h1 z hz c hc)

variable [Fintype κ]

/-- The rank-s roof estimate from translated convex data. The first
    alternative in hchart covers rank-deficient atoms after first variation. -/
theorem roof_bound (ι : Type*) [Fintype ι] [DecidableEq ι]
    (B : Form E) (x : E) (p : κ → ℝ) (z : κ → E) (s r : ℝ)
    (hs : 0 < s) (hr : s < r)
    (A D : Set E) (f : E → ℝ) (hc : ConvexOn ℝ D f)
    (hb : ∀ y ∈ D, f y ≤ f 0 + quad B y) (hsub : A ⊆ D)
    (hmj : ∀ y ∈ A, f y ≤ quad B y)
    (hint : ∀ y ∈ A, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → (-t) • y ∈ D)
    (hp : ∀ i, 0 < p i) (hm : ∑ i, p i = 1)
    (hz : ∑ i, p i • z i = 0) (hatom : ∀ i, z i ∈ A)
    (hopt : ∑ i, p i * quad B (z i) = f 0)
    (hchart : ∀ i, B (z i) (x + z i) ≤ 0 ∨
      Nonempty (Chart ι B A (z i) s r (B (z i) (x + z i)))) :
    f 0 ≤ b s r := by
  have hlo (y) (hy : y ∈ A) : f 0 ≤ quad B y := by
    obtain ⟨ε,he,hy'⟩ := hint y hy
    exact roof_contact B f hc hb (hsub hy) (hmj y hy) he hy'
  have hpoint := contact_all p (fun i => quad B (z i)) hp hm (f 0)
    (fun i => hlo _ (hatom i)) hopt
  apply face_bound B x p z (b s r) (f 0) (fun i => (hp i).le) hm hz hopt.ge
  intro i
  rcases (hchart i) with h | H
  · exact h.trans (b_nonneg hs hr.le)
  · obtain ⟨M⟩ := H
    exact (chart_bound hs hr M (fun y hy => (hpoint i).trans_le (hlo y hy))).1

end Ancilla
end
