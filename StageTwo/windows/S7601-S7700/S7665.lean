import Joins.G77
import Direct300.Search

namespace Direct300.S7665
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26495128919 26498430053 89238046530 89249690480

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7665
