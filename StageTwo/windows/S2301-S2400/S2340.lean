import Joins.G24
import Direct300.Search

namespace Direct300.S2340
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8542157015 8545636123 27231863040 27243508048

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2340
