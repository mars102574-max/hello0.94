import Joins.G57
import Direct300.Search

namespace Direct300.S5629
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19731227886 19734573514 65530965538 65542609490

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5629
