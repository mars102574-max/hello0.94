import Lean.Elab.Term
import Psi094.Orbit.Data

/-! Propose one output as a numeral, no arithmetical facts are assumed. -/
namespace Psi094.Orbit
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 65536

elab "proposeBlock" i:num : term => do
  let fs := Data.blocks[i.getNat]?.getD []
  return mkRawNatLit (rows low 12 fs)

end Psi094.Orbit
