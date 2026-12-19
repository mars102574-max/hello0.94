import Joins.G12
import Direct300.Search

namespace Direct300.S1126
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4255924064 4259518309 13095708299 13107340269

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1126
