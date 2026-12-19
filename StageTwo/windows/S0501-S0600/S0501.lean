import Joins.G06
import Direct300.Search

namespace Direct300.S0501
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1971747207 1975482698 5825727286 5837359258

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0501
