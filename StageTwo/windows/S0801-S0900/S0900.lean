import Joins.G09
import Direct300.Search

namespace Direct300.S0900
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3439483483 3443115756 10466883164 10478515135

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0900
