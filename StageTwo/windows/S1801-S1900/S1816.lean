import Joins.G19
import Direct300.Search

namespace Direct300.S1816
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6708981764 6712501289 21129878097 21141523105

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1816
