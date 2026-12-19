import Joins.G06
import Direct300.Search

namespace Direct300.S0551
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2158094211 2161812555 6407325768 6418957736

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0551
