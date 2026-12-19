import Joins.G22
import Direct300.Search

namespace Direct300.S2154
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7893836000 7897328212 25065891283 25077536292

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2154
