import Joins.G60
import Direct300.Search

namespace Direct300.S5970
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20870614951 20873952012 69501552285 69513196235

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5970
