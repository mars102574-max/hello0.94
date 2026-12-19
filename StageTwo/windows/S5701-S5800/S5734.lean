import Joins.G58
import Direct300.Search

namespace Direct300.S5734
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20082378054 20085720985 66753580226 66765224176

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5734
