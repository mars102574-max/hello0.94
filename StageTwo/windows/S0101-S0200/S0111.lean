import Joins.G02
import Direct300.Search

namespace Direct300.S0111
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 470208114 474243924 1282000283 1293648797

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0111
