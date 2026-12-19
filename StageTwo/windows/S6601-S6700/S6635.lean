import Joins.G67
import Direct300.Search

namespace Direct300.S6635
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23084592164 23087913950 77244778640 77256422591

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6635
