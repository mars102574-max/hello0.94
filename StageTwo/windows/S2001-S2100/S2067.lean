import Joins.G21
import Direct300.Search

namespace Direct300.S2067
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7589727089 7593225860 24052775463 24064420471

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2067
