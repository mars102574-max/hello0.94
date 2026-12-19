import Joins.G23
import Direct300.Search

namespace Direct300.S2251
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8232242776 8235728007 26195457199 26207102208

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2251
