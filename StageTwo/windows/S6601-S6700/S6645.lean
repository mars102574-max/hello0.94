import Joins.G67
import Direct300.Search

namespace Direct300.S6645
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23117809047 23121130616 77361218136 77372862086

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6645
