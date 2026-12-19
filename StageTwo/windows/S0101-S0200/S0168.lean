import Joins.G02
import Direct300.Search

namespace Direct300.S0168
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 697666250 701616432 1945965557 1957614069

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0168
