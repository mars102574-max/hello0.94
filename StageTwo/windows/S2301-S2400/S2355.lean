import Joins.G24
import Direct300.Search

namespace Direct300.S2355
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8594336579 8597814680 27406538178 27418183187

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2355
