import Joins.G20
import Direct300.Search

namespace Direct300.S1983
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7295550867 7299056263 23074594671 23086239681

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1983
