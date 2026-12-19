import Joins.G26
import Direct300.Search

namespace Direct300.S2523
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9177742506 9181209785 29362899762 29374544774

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2523
