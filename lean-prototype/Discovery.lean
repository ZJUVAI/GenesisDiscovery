import Std

-- Candidate integer lower bounds for a*x² + b*y² ≥ c*x*y on a 32×32 grid.
-- The grid generates conjectures. The proof stage checks the universal statement.
-- Separate scalar loop arguments avoid allocating a boxed (c,y) on each step.
private partial def scan (a b x y best : UInt64) : UInt64 :=
  if x > 32 then best
  else if y > 32 then scan a b (x+1) 1 best
  else scan a b x (y+1) (min best ((a*x*x+b*y*y)/(x*y)))

def discover (n : UInt64) : Array UInt64 := Id.run do
  let mut out := #[]
  let mut a := 1
  while a ≤ n do
    let mut b := a
    while b ≤ n do
      let c := scan a b 1 1 0xffffffffffffffff
      out := out.push c
      b := b + 1
    a := a + 1
  return out

def main (args : List String) : IO Unit := do
  let n := (args.headD "16").toNat!.toUInt64
  if n != 16 then throw (IO.userError "expected n=16")
  for _ in [:8] do
    let t ← IO.monoNanosNow
    let v := discover n
    let dt := (← IO.monoNanosNow) - t
    IO.println ("{\"ns\":" ++ toString dt ++ ",\"values\":" ++ toString v.toList ++ "}")
