import Joins.G07
import Direct300.Search

namespace Direct300.S0602
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2347327776 2351030301 7000556219 7012188189

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0602
