import Std.Tactic.BVDecide.LRAT.Parser
import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat
open Std.Tactic.BVDecide

def words (line : String) : List String :=
  (line.trim.splitOn " ").filter (· != "")

def requireSome (x : Option α) (err : String) : Except String α :=
  match x with
  | some val => .ok val
  | none => .error err

def parseClause (n : Nat) (line : String) : Except String (CNF.Clause Nat) := do
  let xs : List Int ← (words line).mapM fun s =>
    requireSome s.toInt? s!"Invalid DIMACS literal: {s}"
  match xs.reverse with
  | 0 :: rev =>
    rev.reverse.mapM fun lit =>
      if lit ≠ 0 && lit.natAbs ≤ n then
        .ok (lit.natAbs - 1, lit > 0)
      else .error s!"DIMACS literal out of range: {lit}"
  | _ => .error "Missing DIMACS clause terminator"

def parseDimacs (content : String) : Except String (CNF Nat) := do
  let rows := (content.splitOn "\n").filter fun line => !((words line).isEmpty)
  match rows with
  | header :: clauses =>
    match words header with
    | ["p", "cnf", variables, count] =>
      let n ← requireSome variables.toNat? "Invalid variable count"
      let m ← requireSome count.toNat? "Invalid clause count"
      if clauses.length ≠ m then throw "Clause count differs from header"
      clauses.mapM (parseClause n)
    | _ => throw "Invalid DIMACS header"
  | [] => throw "Missing DIMACS header"

theorem acceptedCertificateIsUnsat (cnf : CNF Nat) (certificate : Array LRAT.IntAction) :
    LRAT.check certificate cnf = true → cnf.Unsat :=
  LRAT.check_sound certificate cnf

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Pass one or more certificate path stems."
  for stem in args do
    let raw ← IO.FS.readFile (stem ++ ".cnf")
    let cnf ← IO.ofExcept (parseDimacs raw)
    let proof ← LRAT.loadLRATProof (stem ++ ".lrat")
    if LRAT.check proof cnf then
      IO.println s!"PASS {stem} ({cnf.length} clauses, {proof.size} actions)"
    else
      throw <| IO.userError s!"LRAT certificate rejected: {stem}"
