import Joins.G51
import Direct300.Search

namespace Direct300.S5072
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17863530072 17866890981 59045285719 59056929668

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5072
