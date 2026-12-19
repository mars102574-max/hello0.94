import Joins.G06
import Direct300.Search

namespace Direct300.S0512
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2012817875 2016549437 5953678953 5965310922

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0512
