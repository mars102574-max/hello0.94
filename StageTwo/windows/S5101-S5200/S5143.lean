import Joins.G52
import Direct300.Search

namespace Direct300.S5143
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18102082808 18105441670 59872006129 59883650077

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5143
