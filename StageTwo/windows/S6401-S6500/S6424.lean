import Joins.G65
import Direct300.Search

namespace Direct300.S6424
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22383204290 22386530735 74787905318 74799549265

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6424
