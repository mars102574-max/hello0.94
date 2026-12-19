import Joins.G77
import Direct300.Search

namespace Direct300.S7687
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26567749584 26571050311 89494213414 89505857365

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7687
