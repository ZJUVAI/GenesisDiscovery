import SOS
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Domain-checked reductions for real inequalities. The search code never sees
benchmark labels. Each reduction constructs an ordinary proof term. -/
namespace Genesis
set_option maxHeartbeats 800000

-- Cauchy in Engel form. Combine two fractions, then fold in further terms.
theorem engel (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x+y)^2 / (a+b) ≤ x^2/a + y^2/b := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

theorem engel3 (x y z a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (x+y+z)^2 / (a+b+c) ≤ x^2/a + y^2/b + z^2/c :=
  (engel (x+y) z (a+b) c (by positivity) hc).trans
    (add_le_add (engel x y a b ha hb) le_rfl)

-- Tangent and reverse rational envelope at the point t².
theorem rootBounds (x t : ℝ) (hx : 0 ≤ x) (_ht : 0 < t) :
    2*t*Real.sqrt x ≤ x+t^2 ∧ 2*t*x ≤ (x+t^2)*Real.sqrt x := by
  have h : 2*t*Real.sqrt x ≤ x+t^2 := by
    nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x-t)]
  refine ⟨h, ?_⟩
  calc
    _ = 2*t*Real.sqrt x * Real.sqrt x := by rw [mul_assoc (2*t), ← sq, Real.sq_sqrt hx]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

theorem cubicTangent (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    3*t^2*x ≤ x^3+2*t^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ x+2*t by positivity)]

theorem reciprocalTangent (x t : ℝ) (hx : 0 < x) :
    2*t - t^2*x ≤ 1/x := by
  apply (le_div_iff₀ hx).2
  nlinarith only [sq_nonneg (1-t*x)]

theorem pairBound (x y : ℝ) : 2*x*y ≤ x^2+y^2 := by
  nlinarith only [sq_nonneg (x-y)]

theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*(x*y*z) ≤ (x+y+z)^3 := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁:=1/3) (w₂:=1/3) (w₃:=1/3) (by norm_num) (by norm_num) (by norm_num)
    hx hy hz (by norm_num)
  have cubert (a : ℝ) (ha : 0 ≤ a) : (a ^ ((1:ℝ)/3))^3 = a := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have h3 := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow, mul_pow, cubert x hx, cubert y hy, cubert z hz] at h3
  linarith only [h3]

-- Splitting the order makes the gaps independent nonnegative variables.
theorem order3 (a b c : ℝ) :
    (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
    (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) := by
  grind

macro "gaps " h:ident " then " k:ident : tactic =>
  `(tactic| (
    obtain ⟨v, hv, ev⟩ := exists_nonneg_add_of_le $k
    obtain ⟨u, hu, eu⟩ := exists_nonneg_add_of_le $h
    rw [← ev, ← eu]
    apply sub_nonneg.mp
    ring_nf
    first | positivity | norm_num; done))

macro "ordered " x:term:max y:term:max z:term:max : tactic =>
  `(tactic| (
    rcases order3 $x $y $z with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    all_goals gaps h then k))

open Lean Meta Elab Tactic

private def realVars : TacticM (Array Expr) := do
  let mut xs := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type.isConstOf ``Real then xs := xs.push d.toExpr
  return xs

private def args2? (e : Expr) (op : Name) : Option (Expr × Expr) :=
  if e.isAppOf op && e.getAppNumArgs ≥ 2 then some (e.appFn!.appArg!, e.appArg!) else none

private partial def sumTerms (e : Expr) : List Expr :=
  match args2? e ``HAdd.hAdd with
  | some (a,b) => sumTerms a ++ sumTerms b
  | none => [e]

private def asTerm (e : Expr) : TacticM Term := Term.exprToSyntax e

private def num (k : Nat) : Term := ⟨Syntax.mkNumLit (toString k)⟩

private def has (e : Expr) (op : Name) : Bool := (e.find? (·.isAppOf op)).isSome

-- A failed branch restores the original proof state, including all assumptions.
private def closeWith (t : TSyntax `tactic) : TacticM Bool :=
  do
    let saved ← saveState
    try
      withoutRecover do
        evalTactic t
        done
      return true
    catch _ =>
      saved.restore
      return false

elab "buffalo" : tactic => withMainContext do
  let xs ← realVars
  unless xs.size == 3 || xs.size == 2 do failure
  let x ← asTerm xs[0]!
  let y ← asTerm xs[1]!
  if xs.size == 3 then
    let z ← asTerm xs[2]!
    evalTactic (← `(tactic| ordered $x $y $z))
  else
    evalTactic (← `(tactic| (
      rcases le_total $x $y with h|h
      all_goals
        obtain ⟨u, hu, eu⟩ := exists_nonneg_add_of_le h
        rw [← eu]
        apply sub_nonneg.mp
        ring_nf
        positivity)))

-- Parse n²/d or 1/d, preserving the original denominator.
private def fraction? (e : Expr) : TacticM (Option (Term × Term)) := do
  let some (n,d) := args2? e ``HDiv.hDiv | return none
  if n.isAppOf ``OfNat.ofNat && n.appFn!.appArg!.rawNatLit? == some 1 then return some (num 1, ← asTerm d)
  let some (x,p) := args2? n ``HPow.hPow | return none
  if (← getNatValue? p) != some 2 then return none
  return some (← asTerm x, ← asTerm d)

elab "engel_reduce" : tactic => withMainContext do
  let g ← getMainTarget
  let some rhs := (args2? g ``LE.le).map Prod.snd <|> (args2? g ``GE.ge).map Prod.fst | failure
  let parts := sumTerms rhs
  unless parts.length == 2 || parts.length == 3 do failure
  let some (x,a) ← fraction? parts[0]! | failure
  let some (y,b) ← fraction? parts[1]! | failure
  if parts.length == 2 then
    evalTactic (← `(tactic| (
      have he := engel $x $y $a $b (by positivity) (by positivity)
      try simp only [one_pow] at he
      refine le_trans ?_ he)))
  else
    let some (z,c) ← fraction? parts[2]! | failure
    evalTactic (← `(tactic| (
      have he := engel3 $x $y $z $a $b $c (by positivity) (by positivity) (by positivity)
      try simp only [one_pow] at he
      refine le_trans ?_ he)))

-- Lift each square root with a checked equation, then add rational envelopes.
private partial def roots (e : Expr) : List Expr :=
  if e.isAppOf ``Real.sqrt then e.appArg! :: roots e.appArg!
  else if e.isApp then roots e.appFn! ++ roots e.appArg! else []

elab "lift_roots" : tactic => withMainContext do
  let rs := (roots (← getMainTarget)).eraseDups.take 6
  if rs.isEmpty then failure
  for r in rs do
    let x ← asTerm r
    evalTactic (← `(tactic| (
      have := Real.sqrt_nonneg $x
      have := Real.sq_sqrt (x := $x) (by first | positivity | linarith)
      obtain ⟨_, _⟩ := rootBounds $x 1 (by first | positivity | linarith) (by norm_num))))

-- Supply the scalar consequences of a normalization and the equality-point
-- tangents. These are local theorems, not global assumptions.
elab "seed_bounds" : tactic => withMainContext do
  let xs ← realVars
  unless xs.size ≥ 1 && xs.size ≤ 6 do failure
  let mut equalities := #[]
  for d in ← getLCtx do
    if let some (ty,_,_) := d.type.eq? then
      if ty.isConstOf ``Real then equalities := equalities.push d.toExpr
  for eqn in equalities.take 3 do
    let h ← asTerm eqn
    evalTactic (← `(tactic| (
      have := congrArg (fun u : ℝ => u^2) $h
      have := congrArg (fun u : ℝ => u^3) $h)))
  let g ← getMainTarget
  if xs.size == 3 then
    let x ← asTerm xs[0]!
    let y ← asTerm xs[1]!
    let z ← asTerm xs[2]!
    evalTactic (← `(tactic| try have := amgm3 $x $y $z (by positivity) (by positivity) (by positivity)))
  for i in [:xs.size] do
    let x ← asTerm xs[i]!
    let n := num xs.size
    if has g ``HPow.hPow then
      evalTactic (← `(tactic| (
        try have := cubicTangent $x (1/$n) (by positivity) (by positivity)
        try have := cubicTangent $x 1 (by positivity) (by positivity)
        have := sq_nonneg ($x - 1/$n))))
    if has g ``HDiv.hDiv then
      evalTactic (← `(tactic| (
        try have := reciprocalTangent $x 1 (by positivity)
        try have := reciprocalTangent $x $n (by positivity))))
    if xs.size ≤ 4 then
      for j in [i+1:xs.size] do
        let y ← asTerm xs[j]!
        evalTactic (← `(tactic| have := pairBound $x $y))

-- Degree computation is only a search heuristic. Rewriting t = 1 and
-- checking the original goal prevents an incorrect scaling argument.
private partial def degree (e : Expr) : MetaM (Option Nat) := do
  if !e.hasFVar then return some 0
  if e.isFVar then return some 1
  if e.isAppOf ``Neg.neg then return ← degree e.appArg!
  if let some (x,p) := args2? e ``HPow.hPow then
    let some k ← getNatValue? p | return none
    return (← degree x).map (· * k)
  if let some (x,d) := args2? e ``HDiv.hDiv then
    if !d.hasFVar then return ← degree x
  for op in [``HMul.hMul, ``HAdd.hAdd, ``HSub.hSub] do
    if let some (x,y) := args2? e op then
      let some a ← degree x | return none
      let some b ← degree y | return none
      if op == ``HMul.hMul then return some (a+b)
      if a == b then return some a
  return none

elab "scale_constant" : tactic => withMainContext do
  let g ← getMainTarget
  let some (l,r) := args2? g ``LE.le <|> (args2? g ``GE.ge).map Prod.swap | failure
  let some dl ← degree l | failure
  let some dr ← degree r | failure
  let diff := max dl dr - min dl dr
  unless diff > 0 && diff ≤ 12 do failure
  for decl in ← getLCtx do
    let some (ty,s,k) := decl.type.eq? | continue
    unless ty.isConstOf ``Real && !k.hasFVar do continue
    let some d ← degree s | continue
    unless d > 0 && diff % d == 0 do continue
    let h ← asTerm decl.toExpr
    let x ← asTerm l
    let y ← asTerm r
    let u ← asTerm s
    let c ← asTerm k
    let p := num (diff/d)
    let t ← `((($u : ℝ) / $c) ^ ($p : ℕ))
    let newGoal ← if dl < dr then `($x * $t ≤ $y) else `($x ≤ $y * $t)
    evalTactic (← `(tactic| (
      have hunit : $t = 1 := by rw [($h), div_self (by norm_num), one_pow]
      suffices reduced : $newGoal by
        rw [hunit, mul_one] at reduced
        exact reduced)))
    return
  failure

-- Change coordinates only when every occurrence is an even power.
private partial def evenOnly (v e : Expr) : MetaM Bool := do
  if e == v then return false
  if let some (x,p) := args2? e ``HPow.hPow then
    if x == v then
      let some n ← getNatValue? p | return false
      return [2,4,6,8].contains n
  if e.isApp then return (← evenOnly v e.appFn!) && (← evenOnly v e.appArg!)
  return true

elab "halve_even" : tactic => withMainContext do
  let g ← getMainTarget
  let mut changed := false
  for v in ← realVars do
    unless g.containsFVar v.fvarId! && (← evenOnly v g) do continue
    let x ← asTerm v
    evalTactic (← `(tactic| (
      try rw [show $x ^ 4 = ($x ^ 2)^2 by ring]
      try rw [show $x ^ 6 = ($x ^ 2)^3 by ring]
      try rw [show $x ^ 8 = ($x ^ 2)^4 by ring]
      have hsq := sq_nonneg $x
      generalize $x ^ 2 = u at hsq ⊢)))
    changed := true
  unless changed do failure

-- The two transformed inequalities use monotonicity only on the
-- nonnegative half-line. Neither branch can assume the conclusion.
macro "cube_reduce" : tactic =>
  `(tactic| apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (3:ℕ) ≠ 0)).mp)


-- Two applications of Engel eliminate the three square roots from the
-- lower bound. We require positive weights and radicands before cancelling.
theorem holder3 (a b c x y z t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (bound : t^2 * (a*x+b*y+c*z) ≤ (a+b+c)^3) :
    t ≤ a/√x+b/√y+c/√z := by
  let S := a+b+c
  let R := a*√x+b*√y+c*√z
  let L := a/√x+b/√y+c/√z
  let M := a*x+b*y+c*z
  have hS : 0 < S := by unfold S; positivity
  have hR : 0 < R := by unfold R; positivity
  have hM : 0 < M := by unfold M; positivity
  have hL : 0 < L := by unfold L; positivity
  have h₁ : S^2 ≤ L*R := by
    apply (div_le_iff₀ hR).mp
    apply (engel3 a b c (a*√x) (b*√y) (c*√z) (by positivity) (by positivity) (by positivity)).trans
    unfold L
    apply le_of_eq
    congr 1
    · congr 1 <;> field_simp
    · field_simp
  have h₂ : R^2 ≤ M*S := by
    apply (div_le_iff₀ hS).mp
    apply (engel3 (a*√x) (b*√y) (c*√z) a b c ha hb hc).trans
    unfold M
    simp only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, Real.sq_sqrt hz.le]
    apply le_of_eq
    congr 1
    · congr 1 <;> field_simp
    · field_simp
  apply le_of_sq_le_sq _ hL.le
  apply le_of_mul_le_mul_right _ (mul_pos hM hS)
  calc
    t^2*(M*S) ≤ S^3*S := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bound hS.le
    _ = (S^2)^2 := by ring
    _ ≤ (L*R)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ L^2*(M*S) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

private def rootQuotient (e : Expr) : TacticM (Term × Term) := do
  let some (p,r) := args2? e ``HDiv.hDiv | failure
  unless r.isAppOf ``Real.sqrt do failure
  return (← asTerm p, ← asTerm r.appArg!)

elab "holder_reduce" : tactic => withMainContext do
  let g ← getMainTarget
  let some (l,r) := args2? g ``LE.le <|> (args2? g ``GE.ge).map Prod.swap | failure
  let [u,v,w] := sumTerms r | failure
  let (a,x) ← rootQuotient u
  let (b,y) ← rootQuotient v
  let (c,z) ← rootQuotient w
  let t ← asTerm l
  evalTactic (← `(tactic| refine holder3 $a $b $c $x $y $z $t
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) ?_))

-- Replacing the last factor uses an explicit nonzero proof for the prefix.
elab "unit_product" : tactic => withMainContext do
  for decl in ← getLCtx do
    let some (ty,l,r) := decl.type.eq? | continue
    unless ty.isConstOf ``Real && !r.hasFVar do continue
    let some (p,x) := args2? l ``HMul.hMul | continue
    unless x.isFVar && !p.containsFVar x.fvarId! do continue
    let a ← asTerm p
    let b ← asTerm x
    let h ← asTerm decl.toExpr
    let k ← asTerm r
    if ← tryTactic (evalTactic (← `(tactic| (
      have he : $b = $k / $a := (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact $h)
      rw [he])))) then return
  failure

elab "genesis_step" : tactic => withMainContext do
  let g ← getMainTarget
  let xs ← realVars
  let divs := has g ``HDiv.hDiv
  let radical := has g ``Real.sqrt
  let eq := g.isAppOf ``Eq
  let mut constrained := false
  for d in ← getLCtx do
    if d.type.isAppOf ``Eq then constrained := true
  if ← closeWith (← `(tactic| first | assumption | positivity | ring1)) then return
  if ← closeWith (← `(tactic| linarith)) then return
  if eq && constrained then
    if ← closeWith (← `(tactic| (subst_vars; first | norm_num; done | ring1 | linarith))) then return
  if has g ``abs then
    if ← closeWith (← `(tactic| (simp only [abs_eq_max_neg, max_def]; split_ifs <;> linarith))) then return
  if radical then
    if ← closeWith (← `(tactic| (holder_reduce; first | ring1 | buffalo | sos))) then return
    if ← closeWith (← `(tactic| (lift_roots; linarith))) then return
    if ← closeWith (← `(tactic| (apply le_of_sq_le_sq _ (by positivity); lift_roots; nlinarith))) then return
    if ← closeWith (← `(tactic| (lift_roots; nlinarith))) then return
  if divs then
    if ← closeWith (← `(tactic| (engel_reduce; field_simp <;> first | ring1 | nlinarith))) then return
    if ← closeWith (← `(tactic| (field_simp <;> first | ring1 | positivity | linarith))) then return
  if !eq && xs.size ≤ 4 then
    if ← closeWith (← `(tactic| (seed_bounds; linarith))) then return
    if constrained && xs.size == 3 then
      if ← closeWith (← `(tactic| (cube_reduce; seed_bounds; linarith))) then return
  if xs.size ≤ 6 then
    if ← closeWith (← `(tactic| nlinarith)) then return
  if eq then
    if ← closeWith (← `(tactic| (field_simp <;> grind))) then return
  if !eq && xs.size ≤ 3 && !radical then
    if ← closeWith (← `(tactic| buffalo)) then return
    if constrained then
      if ← closeWith (← `(tactic| (scale_constant; buffalo))) then return
  if constrained then
    if ← closeWith (← `(tactic| (unit_product; field_simp <;> first | ring1 | nlinarith))) then return
  if divs then
    if ← closeWith (← `(tactic| (field_simp <;> first | nlinarith | buffalo | sos))) then return
  if ← closeWith (← `(tactic| sos)) then return
  if ← closeWith (← `(tactic| (halve_even; sos))) then return
  if constrained then
    if ← closeWith (← `(tactic| (scale_constant; sos))) then return
  if radical then
    if ← closeWith (← `(tactic| (lift_roots; field_simp at *; sos))) then return
  evalTactic (← `(tactic| sos (config := {maxRefutationPower := 1})))

macro "genesis" : tactic =>
  `(tactic| (intros; (repeat' apply And.intro); all_goals genesis_step))

end Genesis
