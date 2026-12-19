import Joins.G48
import Direct300.Search

namespace Direct300.S4750
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16779770885 16783141484 55295934011 55307577960

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4750
