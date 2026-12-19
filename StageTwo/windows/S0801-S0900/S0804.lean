import Joins.G09
import Direct300.Search

namespace Direct300.S0804
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3089861482 3093513197 9350214083 9361846050

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0804
