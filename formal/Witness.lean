import Lean

/-! A finite witness for the lower bound in Proposition 7.3 (identity case).
The data are read from the public rule table in the repository root. -/

namespace FiringSquad

inductive State where
  | L | G | A | B | F | wall
  deriving DecidableEq, BEq, Inhabited
open State

def code : State → Nat
  | L => 0 | G => 1 | A => 2 | B => 3 | F => 4 | wall => 5

def decode : Nat → State
  | 0 => L | 1 => G | 2 => A | 3 => B | 4 => F | _ => wall

def address (l c r : State) := 36 * code l + 6 * code c + code r

-- Parse the bytes at elaboration time. The kernel sees a concrete table.
open Lean Elab Term in
elab "witnessData%" : term => do
  let symbols := ["L", "G", "A", "B", "F", "*"]
  let mut data := Array.replicate 216 5
  for line in (include_str "../witness.txt").splitOn "\n" do
    match line.splitOn " " with
    | [l, c, r, out] =>
      let fields := [l, c, r, out].map symbols.idxOf
      match fields with
      | [a,b,d,o] =>
        unless a < 6 && b < 4 && d < 6 && o < 5 do
          throwError "invalid rule entry"
        data := data.set! (36*a + 6*b + d) o
      | _ => throwError "invalid rule entry"
    | _ => pure ()
  return toExpr data.toList

def outputs : List Nat := witnessData%

def rule (l c r : State) : State :=
  decode (outputs[address l c r]?.getD 5)

def working := [L, G, A, B]

def inClass : Bool :=
  rule L L L == L && rule L L wall == L &&
  working.all (fun l => working.all (fun c => working.all (fun r =>
    rule l c r == rule r c l &&
    (c != G || (l == G && r == G) || rule l c r == G))))

def step (row : List State) : List State :=
  (List.range row.length).map fun i =>
    let l := if i == 0 then wall else row[i-1]?.getD wall
    rule l (row[i]?.getD wall) (row[i+1]?.getD wall)

def firstFireAfter : Nat → List State → Bool
  | 0, row => row.all (· == F)
  | t+1, row => !row.contains F && firstFireAfter t (step row)

def succeeds (n : Nat) : Bool :=
  firstFireAfter (2*n - 2) (G :: List.replicate (n-1) L)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem witness_in_class : inClass = true := by decide
theorem witness_synchronizes : ∀ i : Fin 11, succeeds (2 + i.val) = true := by decide

#print axioms witness_in_class
#print axioms witness_synchronizes
end FiringSquad
