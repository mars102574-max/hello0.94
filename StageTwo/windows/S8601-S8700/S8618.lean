import Joins.G87
import Direct300.Search

namespace Direct300.S8618
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29633046772 29636331319 100334730312 100346374262

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8618
