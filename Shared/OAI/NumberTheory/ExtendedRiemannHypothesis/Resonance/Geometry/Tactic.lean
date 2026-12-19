module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
public import OAI.NumberTheory.Transcendence.Arith.Scl

public meta section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

scoped syntax &"pulse_bound " term:max (colGt &" unfold " "[" ident,* "]")?
  (colGt " [" term,* "]")? : tactic

macro_rules
  | `(tactic| pulse_bound $p $[unfold [$ids,*]]? $[[$ts,*]]?) => do
    let ids := (ids.map (·.getElems)).getD #[]
    let ts := (ts.map (·.getElems)).getD #[]
    `(tactic| scl -generic
        unfold [Params.chi, Params.T, Params.U, Params.g, Params.wf, Params.W,
          Params.eta, Params.c, Params.sigma, Params.zeta, Params.w0, Params.kappa, $ids,*]
        only [Params.B_ge $p, Params.q_ge $p, Params.k_ge $p, Params.k_le $p,
          Params.q_bound $p, $ts,*])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
