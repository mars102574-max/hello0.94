import Joins.G52
import Direct300.Search

namespace Direct300.S5106
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17977784729 17981144655 59441179999 59452823950

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5106
