import Joins.G20
import Direct300.Search

namespace Direct300.S1934
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7123686745 7127196147 22503989211 22515634218

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1934
