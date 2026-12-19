import Joins.G88
import Direct300.Search

namespace Direct300.S8733
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30010663024 30013945704 101673784496 101685428443

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8733
