import Joins.G66
import Direct300.Search

namespace Direct300.S6580
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22901860420 22905183405 76604361423 76616005374

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6580
