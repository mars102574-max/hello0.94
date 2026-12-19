import Joins.G29
import Direct300.Search

namespace Direct300.S2814
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10184205029 10187655297 32751597505 32763242515

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2814
