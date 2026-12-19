import Joins.G71
import Direct300.Search

namespace Direct300.S7008
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24322142414 24325456343 81587971770 81599615721

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7008
