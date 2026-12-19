import Joins.G13
import Direct300.Search

namespace Direct300.S1250
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4700740021 4704320797 14538802761 14550447769

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1250
