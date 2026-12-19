import Joins.G64
import Direct300.Search

namespace Direct300.S6371
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22206870415 22210198057 74170775998 74182419946

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6371
