import Joins.G66
import Direct300.Search

namespace Direct300.S6553
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22812131540 22815455117 76289974791 76301618739

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6553
