import Joins.G80
import Direct300.Search

namespace Direct300.S7976
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27520899864 27524195350 92859314795 92870958745

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7976
