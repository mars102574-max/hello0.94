import Joins.G60
import Direct300.Search

namespace Direct300.S5992
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20944024677 20947361203 69757719175 69769363123

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5992
