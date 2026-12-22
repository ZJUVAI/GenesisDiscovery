import Genesis
open Genesis
set_option maxHeartbeats 1500000
example (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*(a-b)*(a-c)+b*(b-c)*(b-a)+c*(c-a)*(c-b) ≥ 0 := by buffalo
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≥ 2*a*b := by buffalo
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c=1) : a^3+b^3+c^3 ≥ 1/9 := by seed_bounds; linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*b*c=1) : a+b+c ≥ 3 := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  seed_bounds
  linarith
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c=1) : 1/a+1/b+1/c ≥ 9 := by engel_reduce; rw [h]; norm_num
example (a : ℝ) (ha : 0 ≤ a) : 2*Real.sqrt a ≤ a+1 := by lift_roots; linarith
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    a^2+b^2 ≥ 1/2 := by scale_constant; nlinarith [sq_nonneg (a-b)]
example (a b : ℝ) : a^4+b^4 ≥ 2*a^2*b^2 := by halve_even; sos
example : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a*b*c=1 → a+b+c ≥ 3 := by genesis
example : ∀ a b : ℝ, 0 < a → 0 < b → (a+b ≠ 0) ∧ ((a+b)/(a+b)=1) := by genesis
example : ∀ x : ℝ, 0 ≤ x → 2*Real.sqrt x ≤ x+1 := by genesis
example : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 0 ≤ a*(a-b)*(a-c)+b*(b-c)*(b-a)+c*(c-a)*(c-b) := by genesis

-- Negatives for the original verifier failure modes. No extra premise may
-- enter the local context by choosing a scale or lifting an undefined root.
example (x : ℝ) : True := by
  fail_if_success have : x ≥ 0 := by genesis
  fail_if_success have : (0 : ℝ) = 1 := by genesis
  fail_if_success have : (0 ≤ x ∧ Real.sqrt x = Real.sqrt x) := by genesis
  trivial

example (x : ℝ) : True := by
  fail_if_success have : x ≠ 0 ∧ x / x = 1 := by genesis
  trivial

example (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x+y)^2/(a+b) ≤ x^2/a+y^2/b := by engel_reduce; exact le_rfl

example (x : ℝ) : -x ≤ |x| := by genesis

#print axioms Genesis.amgm3
#print axioms Genesis.engel3
#print axioms Genesis.rootBounds
#print axioms Genesis.order3

example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x+y+z=3) : 1/Real.sqrt x+1/Real.sqrt y+1/Real.sqrt z ≥ 3 := by
  holder_reduce
  linarith

example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x*y*z=1) :
    z=1/(x*y) := by unit_product

#print axioms Genesis.holder3
