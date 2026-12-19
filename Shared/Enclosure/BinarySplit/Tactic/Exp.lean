/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

public import Enclosure.BinarySplit.Functions.Exp
public import Enclosure.BinarySplit.Tactic.Engine
public import Enclosure.BinarySplit.Tactic.Recognizer
public meta import Enclosure.BinarySplit.Tactic.Engine
public meta import Enclosure.BinarySplit.Functions.Exp

@[expose] public section

namespace BSN
open Enclosure

private meta partial def expTermCountAux (u v N L R : ℕ) : ℕ :=
  if L * ((N + 1) * v) ≤ R * ((N + 1) * v - u) then N
  else expTermCountAux u v (N + 1) (L * u) (R * (v * (N + 1)))

private meta def expTermCount (u v D : ℕ) : ℕ := expTermCountAux u v 0 (2 * D) 1

open Lean Elab Term Meta in
meta def expCore (u v D : ℕ) : MetaM (ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ)) := do
  let Q := dyadicDenom D
  let N := expTermCount u v D
  let (T, Qd, P) := evalFoldGen (fun _ => u) (fun m => v * (m + 1)) 0 (N - 1)
  return ((Qd + T) * Q / Qd, Q, N, (T, Qd, P))

open Lean Elab Term Meta in
meta def mkExpPos (u v D : ℕ) : MetaM (Expr × ℕ × ℕ) := do
  let Q := dyadicDenom D
  let N := expTermCount u v D
  let pE := mkApp (mkConst ``expNatP) (natLitShared u)
  let qE := mkApp (mkConst ``expNatQ) (natLitShared v)
  let ((T, Qd, P), hsplit) ← proveBS (fun i => pure (expNatP u i)) (fun i => pure (expNatQ v i))
    pE qE (natLitShared 0) (natLitShared (N - 1)) 0 (N - 1)
  let p := (Qd + T) * Q / Qd
  let app := mkAppN (mkConst ``exp_dyadic_bound)
    #[natLitShared u, natLitShared v, natLitShared N, natLitShared (N - 1), natLitShared Qd,
      natLitShared D,
      natLitShared T, natLitShared P,
      natLitShared Q, natLitShared p, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
      reflBoolTrue, reflBoolTrue, hsplit, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue]
  return (app, p, Q)

open Lean Elab Term Meta in
meta def mkExpCert (u v D kind : ℕ) : MetaM (Expr × Bool × ℕ × ℕ × ℕ × ℕ) := do
  if kind == 2 then
    let D0 := 2 * D
    let Q' := dyadicDenom D
    let (pos, p, Q) ← mkExpPos u v D0
    let p' := Q' * Q / p
    let cert := mkAppN (mkConst ``exp_neg_bound)
      #[natLitShared u, natLitShared v, natLitShared Q, natLitShared D0, natLitShared Q',
        natLitShared D, natLitShared p,
        natLitShared p', reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue,
        reflBoolTrue, reflBoolTrue, reflBoolTrue, reflBoolTrue, pos]
    return (cert, false, p', Q', 1, D)
  if kind == 0 then
    let (pos, p, Q) ← mkExpPos u 1 D
    let cert := mkAppN (mkConst ``exp_int_of_rat)
      #[natLitShared u, toExpr false, natLitShared p, natLitShared Q, natLitShared 1,
        natLitShared D, pos]
    return (cert, false, p, Q, 1, D)
  else
    let (pos, p, Q) ← mkExpPos u v D
    return (pos, false, p, Q, 1, D)

end BSN
