module
public import Solution
public import Lean.Util.CollectAxioms
@[expose] public section

#print axioms Goldbach.goldbachSmallSummand_asymptotic_of_windowAndU2
#print axioms Goldbach.goldbachSmallSummand_of_pracharMeanSquare
#print axioms Goldbach.zeroDensityExponent_certifies_03701

open Lean Elab Command in
run_cmd do
  for root in #[
    `Goldbach.goldbachSmallSummand_asymptotic_of_windowAndU2,
    `Goldbach.goldbachSmallSummand_of_pracharMeanSquare,
    `Goldbach.zeroDensityExponent_certifies_03701
  ] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    if deps.contains `Lean.ofReduceBool then
      throwError m!"Forbidden proof dependency Lean.ofReduceBool in {root}"
