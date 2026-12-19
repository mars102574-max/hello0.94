import Joins.G92
import Direct300.Search

namespace Direct300.S9166
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31430583265 31433859151 106715614586 106727258535

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9166
