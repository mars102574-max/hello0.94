import Joins.G71
import Direct300.Search

namespace Direct300.S7047
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24451370517 24454683651 82042085796 82053729747

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7047
