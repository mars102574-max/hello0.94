import Joins.G23
import Direct300.Search

namespace Direct300.S2219
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8120678084 8124165581 25822816896 25834461905

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2219
