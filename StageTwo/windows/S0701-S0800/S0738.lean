import Joins.G08
import Direct300.Search

namespace Direct300.S0738
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2848356769 2852023385 8582504085 8594136056

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0738
