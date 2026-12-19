import Joins.G80
import Direct300.Search

namespace Direct300.S7904
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27283577997 27286874769 92020950437 92032594385

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7904
