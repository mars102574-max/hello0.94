import Joins.G21
import Direct300.Search

namespace Direct300.S2030
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7460217992 7463719644 23621910115 23633555122

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2030
