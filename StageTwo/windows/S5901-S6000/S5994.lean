import Joins.G60
import Direct300.Search

namespace Direct300.S5994
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20950697705 20954034184 69781007071 69792651024

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5994
