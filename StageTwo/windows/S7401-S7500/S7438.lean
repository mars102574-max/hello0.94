import Joins.G75
import Direct300.Search

namespace Direct300.S7438
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25745286039 25748591455 86594870013 86606513965

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7438
