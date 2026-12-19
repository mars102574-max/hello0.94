import Joins.G75
import Direct300.Search

namespace Direct300.S7480
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25884097020 25887401632 87083915890 87095559837

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7480
