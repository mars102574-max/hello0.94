import Joins.G13
import Direct300.Search

namespace Direct300.S1215
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4575327907 4578913427 14131227430 14142872441

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1215
