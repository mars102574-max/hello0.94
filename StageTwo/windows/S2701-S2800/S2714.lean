import Joins.G28
import Direct300.Search

namespace Direct300.S2714
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9838896235 9842352124 31587096564 31598741575

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2714
