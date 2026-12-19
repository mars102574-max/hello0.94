import Joins.G48
import Direct300.Search

namespace Direct300.S4718
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16671895201 16675266802 54923327632 54934971581

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4718
