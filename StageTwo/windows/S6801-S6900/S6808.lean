import Joins.G69
import Direct300.Search

namespace Direct300.S6808
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23658941246 23662259330 79259181888 79270825840

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6808
