import Joins.G62
import Direct300.Search

namespace Direct300.S6131
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21407571317 21410904516 71376228140 71387872089

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6131
