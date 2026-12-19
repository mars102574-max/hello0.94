import Joins.G48
import Direct300.Search

namespace Direct300.S4730
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16712352340 16715723565 55063055022 55074698973

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4730
