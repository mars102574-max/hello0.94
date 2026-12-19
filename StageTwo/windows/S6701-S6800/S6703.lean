import Joins.G68
import Direct300.Search

namespace Direct300.S6703
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23310424349 23313744668 78036567199 78048211152

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6703
