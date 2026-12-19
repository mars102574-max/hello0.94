import Joins.G59
import Direct300.Search

namespace Direct300.S5805
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20319663238 20323004376 67580300635 67591944586

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5805
