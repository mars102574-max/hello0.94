import Joins.G30
import Direct300.Search

namespace Direct300.S2928
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10577185709 10580629829 34079128582 34090773591

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2928
