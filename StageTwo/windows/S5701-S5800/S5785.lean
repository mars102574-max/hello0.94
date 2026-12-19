import Joins.G58
import Direct300.Search

namespace Direct300.S5785
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20252835210 20256176850 67347421647 67359065595

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5785
