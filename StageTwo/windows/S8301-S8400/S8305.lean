import Joins.G84
import Direct300.Search

namespace Direct300.S8305
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28604169753 28607459519 96690174148 96701818100

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8305
